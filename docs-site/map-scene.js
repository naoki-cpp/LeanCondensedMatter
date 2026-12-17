const goldenAngle = Math.PI * (3 - Math.sqrt(5));

export function createMapScene(hierarchy, width, height) {
  const byName = new Map();
  const regions = [];
  const regionByModule = new Map();
  const pendingClouds = new Map();

  function ensureScope(scope) {
    const clouds = pendingClouds.get(scope);
    if (!clouds) return;
    pendingClouds.delete(scope);
    for (const { points, x, y, radius } of clouds) {
      placeCloud(points, scope, x, y, radius);
    }
  }

  function positionForScope(scope) {
    ensureScope(scope);
    return this.positions.get(scope);
  }

  function placeCloud(points, scope, x, y, radius) {
    points.forEach((point, i) => {
      const distance = radius * .94 * Math.sqrt(i / points.length);
      const angle = goldenAngle * i;
      point.positions.set(scope, { x: x + distance * Math.cos(angle), y: y + distance * Math.sin(angle) });
    });
  }
  // Lay out every level in viewport coordinates, then map it back into the
  // parent's coordinate system so the camera can animate between levels.
  function buildLevel(module, parent, centerX, centerY, zoom) {
    const groups = [...module.children.values()].filter((child) => child.visibleCounts.total).sort((a, b) =>
      b.visibleCounts.total - a.visibleCounts.total || a.name.localeCompare(b.name));
    if (module.declarations.length) groups.push(null);
    if (!groups.length) return [];
    const largest = Math.max(module.declarations.length, groups[0]?.visibleCounts.total ?? 0, 1);
    const ideal = Math.sqrt(groups.length * width / height);
    const columns = Math.min(groups.length, Math.max(1, groups[0]?.aggregate
      ? Math.ceil(groups.length / Math.max(1, Math.round(groups.length / ideal)))
      : Math.round(ideal)));
    const rows = Math.ceil(groups.length / columns);
    const cellWidth = width / columns;
    const cellHeight = height / rows;
    // A summary label has a second line for the declaration count.
    const summary = groups[0]?.aggregate;
    const maxRadius = Math.min(cellWidth * .39, cellHeight * (summary ? .28 : .36));
    return groups.flatMap((child, index) => {
      const row = Math.floor(index / columns);
      const rowSize = Math.min(columns, groups.length - row * columns);
      const x = centerX + (index % columns - (rowSize - 1) / 2) * cellWidth / zoom;
      const y = centerY + ((row - (rows - 1) / 2) * cellHeight - (child ? cellHeight * (summary ? .12 : .06) : 0)) / zoom;
      const count = child ? child.visibleCounts.total : module.declarations.length;
      const radius = maxRadius * Math.sqrt(count / largest) / zoom;
      if (!child) {
        const direct = module.declarations.map((entry) => {
          const point = { entry, region: parent, positions: new Map(), positionForScope };
          byName.set(entry.name, point);
          return point;
        });
        placeCloud(direct, parent, x, y, radius);
        for (const point of direct) Object.assign(point, point.positions.get(parent));
        return direct;
      }
      const name = child.name.replace(/([a-z])([A-Z])/g, "$1 $2");
      const region = { name, moduleName: child.path, module: child, x, y, radius, parent, children: [],
        zoom: Math.hypot(width, height) / (2 * radius) };
      regionByModule.set(child, region);
      (parent?.children ?? regions).push(region);
      if (child.aggregate) {
        region.points = [];
        return region.points;
      }
      region.points = buildLevel(child, region, x, y, region.zoom);
      // Materialize the cloud in its parent only when that scope is viewed.
      if (!pendingClouds.has(parent)) pendingClouds.set(parent, []);
      pendingClouds.get(parent).push({ points: region.points, x, y, radius });
      return region.points;
    });
  }

  const points = buildLevel(hierarchy.root, null, width / 2, height / 2, 1);
  ensureScope(null);
  const bundleCache = new Map();
  function bundlesFor(module) {
    if (!bundleCache.has(module)) {
      bundleCache.set(module, hierarchy.bundles(module).map(({ a, b, ab, ba }) => ({
        a: regionByModule.get(a), b: regionByModule.get(b), ab, ba,
      })));
    }
    return bundleCache.get(module);
  }
  function pointAt(x, y, pointOnScreen, candidates, active, radius = 10) {
    let nearest = null;
    let best = radius;
    for (const point of candidates) {
      if (active !== undefined && point.region !== active) continue;
      const [px, py] = pointOnScreen(point);
      const distance = Math.hypot(x - px, y - py);
      if (distance < best) { best = distance; nearest = point; }
    }
    return nearest;
  }

  return {
    points,
    point: (name) => byName.get(name),
    region: (moduleName) => regionByModule.get(hierarchy.find(moduleName)),
    frame(navigation) {
      const { active, screen, pointOnScreen, view } = navigation;
      ensureScope(active);
      const labels = active?.children ?? regions;
      const visiblePoints = active?.points ?? points;
      function regionAt(x, y) {
        return labels.find((region) => {
          const [px, py] = screen(region.x, region.y);
          const hitRadius = region.radius * view.zoom + 5;
          return Math.hypot(x - px, y - py) <= hitRadius;
        });
      }
      // A cluster represents its module until zoom exposes its individual dots.
      function clusterAt(x, y) {
        const region = regionAt(x, y);
        return !navigation.canPanTouch && region?.points.length > 1 ? region : undefined;
      }
      // Measure finger targets in CSS pixels, independently of the canvas resolution.
      function touchTarget(x, y, scaleX, scaleY) {
        const cluster = clusterAt(x, y);
        if (cluster) return { region: cluster, choices: [] };
        const matches = [];
        for (const point of visiblePoints) {
          const [px, py] = pointOnScreen(point);
          if (px < 0 || py < 0 || px > width || py > height) continue;
          const distance = Math.hypot((px - x) * scaleX, (py - y) * scaleY);
          if (distance <= 24 && !clusterAt(px, py)) matches.push({ point, distance });
        }
        matches.sort((a, b) => a.distance - b.distance);
        const [first, second] = matches;
        if (first && (!second || (first.distance <= 6 && second.distance - first.distance >= 4))) {
          return { point: first.point };
        }
        return { region: regionAt(x, y), choices: matches.map(match => match.point) };
      }
      function target(x, y) {
        const region = regionAt(x, y);
        if (clusterAt(x, y)) return { region };
        // Reserve the gaps between clustered dots for opening the region.
        if (region) {
          const point = pointAt(x, y, pointOnScreen, region.points, undefined, 4);
          return point ? { point } : { region };
        }
        return { point: pointAt(x, y, pointOnScreen, visiblePoints, active) };
      }
      return {
        labels, points: visiblePoints, screen, pointOnScreen, target, touchTarget,
        bundles: bundlesFor(active?.module ?? hierarchy.root),
      };
    },
  };
}
