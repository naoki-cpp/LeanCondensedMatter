import { test } from "node:test";
import assert from "node:assert/strict";
import { buildDeclarationHierarchy } from "../declaration-hierarchy.js";
import { declarationAllowed } from "../declaration-model.js";
import { createMapNavigation } from "../map-navigation.js";
import { createMapScene } from "../map-scene.js";
import { createDeclarationVisibility } from "../declaration-visibility.js";

test("map labels and hit tests use the same visible child regions", () => {
  const hierarchy = buildDeclarationHierarchy([
    { name: "left", module: "Example.Left", kind: "def" },
    { name: "right", module: "Example.Right", kind: "theorem" },
  ]);
  const scene = createMapScene(hierarchy, 960, 670);
  const navigation = createMapNavigation(960, 670);
  const example = scene.region("Example");
  const left = scene.region("Example.Left");
  navigation.open(example, false);
  const frame = scene.frame(navigation);
  assert.ok(frame.labels.includes(left));
  const [x, y] = frame.screen(left.x, left.y);
  assert.equal(frame.target(x + 8, y).region, left);
  assert.equal(frame.target(x, y).point, scene.point("left"));
  const theorem = scene.point("right");
  assert.equal(frame.target(...frame.pointOnScreen(theorem)).point, theorem);
  assert.equal(frame.target(0, 0).point, null);
  navigation.open(left, false);
  const leaf = scene.frame(navigation);
  assert.equal(leaf.target(...leaf.pointOnScreen(scene.point("left"))).point.entry.name, "left");
});

test("touch uses a 24 CSS pixel radius and ranks nearby declarations by distance", () => {
  const hierarchy = buildDeclarationHierarchy(["a", "b", "c"].map(name =>
    ({ name, module: "Example", kind: "theorem" })));
  const scene = createMapScene(hierarchy, 960, 670);
  const nav = createMapNavigation(960, 670);
  nav.open(scene.region("Example"), false);
  const frame = scene.frame(nav);
  const [x, y] = frame.pointOnScreen(scene.point("a"));
  assert.equal(frame.touchTarget(x + 60, y, .4, .4).point, scene.point("a"));
  assert.ok(frame.touchTarget(x + 61, y, .4, .4).point !== scene.point("a"));
  const [bx, by] = frame.pointOnScreen(scene.point("b"));
  assert.equal(frame.touchTarget(bx, by, .05, .05).point, scene.point("b"));
  const dense = frame.touchTarget(bx, by, .01, .01).choices;
  assert.equal(dense.length, 3);
  assert.equal(dense[0], scene.point("b"));
});

test("catalog visibility agrees across search, module filtering, and map hierarchy", () => {
  const catalog = [
    { name: "a", module: "A", kind: "theorem" },
    { name: "b", module: "B", kind: "def", generated: true },
    { name: "c", module: "A", kind: "abbrev" },
  ];
  const visibility = createDeclarationVisibility(catalog, "definition", false);
  assert.deepEqual(visibility.entries.map(({ name }) => name), ["c"]);
  assert.equal(visibility.allows("c", "A"), true);
  assert.equal(visibility.allows("c", "B"), false);
  assert.equal(visibility.mapHierarchy().find("B"), null);
  assert.equal(createDeclarationVisibility(catalog, "definition", true).allows("b", "B"), true);
});
import { ZOOM_STEP, createCameraFrames, zoomFactorForKey, zoomFactorForWheel } from "../map-zoom.js";

test("camera scheduling ignores repeat starts and cancels pending frames", (t) => {
  const callbacks = new Map();
  let id = 0;
  const schedule = (step) => {
    callbacks.set(++id, step);
    return id;
  };
  const raf = globalThis.requestAnimationFrame;
  const cancel = globalThis.cancelAnimationFrame;
  globalThis.requestAnimationFrame = schedule;
  globalThis.cancelAnimationFrame = (frame) => callbacks.delete(frame);
  t.after(() => {
    globalThis.requestAnimationFrame = raf;
    globalThis.cancelAnimationFrame = cancel;
  });
  const frames = createCameraFrames();
  frames.start(() => true);
  frames.start(() => assert.fail("Existing frame was replaced"));
  assert.equal(callbacks.size, 1);
  const first = callbacks.get(1);
  callbacks.delete(1);
  first(100);
  assert.equal(frames.running, true);
  frames.stop();
  assert.equal(frames.running, false);
  assert.equal(callbacks.size, 0);
});

test("shared zoom input matches reciprocal steps and leaves ordinary scrolling alone", () => {
  assert.equal(zoomFactorForKey("+"), ZOOM_STEP);
  assert.equal(zoomFactorForKey("-"), 1 / ZOOM_STEP);
  assert.equal(zoomFactorForWheel({ deltaY: -40 }), null);
  assert.equal(zoomFactorForWheel({ ctrlKey: true, deltaY: 0 }), null);
  const wheelIn = zoomFactorForWheel({ ctrlKey: true, deltaY: -2, deltaMode: 1 });
  const wheelOut = zoomFactorForWheel({ metaKey: true, deltaY: 32, deltaMode: 0 });
  assert.ok(wheelIn > 1 && wheelOut < 1);
  assert.ok(Math.abs(wheelIn * wheelOut - 1) < Number.EPSILON);
});

test("module paths, subtree counts, and directional sibling dependencies share one hierarchy", () => {
  const entries = [
    { name: "outer", module: "LeanCondensedMatter.A", kind: "def", dependencies: ["left", "neighbor"] },
    { name: "left", module: "A.Left.Deep", kind: "theorem", dependencies: ["right", "right", "neighbor", "missing"] },
    { name: "right", module: "A.Right", kind: "theorem", axioms: ["sorryAx"], dependencies: ["left"] },
    { name: "neighbor", module: "AB", kind: "opaque" },
    { name: "generated", module: "A.Right", kind: "def", generated: true },
  ];
  const hierarchy = buildDeclarationHierarchy(entries, ["A.Empty"]);
  const a = hierarchy.find("LeanCondensedMatter.A");
  assert.equal(a, hierarchy.find("A"));
  assert.equal(hierarchy.find("LeanCondensedMatter"), hierarchy.root);
  assert.equal(hierarchy.find("A.Missing"), null);
  assert.equal(hierarchy.find("A.Empty").entries.length, 0);
  assert.deepEqual(a.declarations.map(({ name }) => name), ["outer"]);
  assert.deepEqual(a.entries.map(({ name }) => name), ["outer", "left", "generated", "right"]);
  assert.deepEqual(a.counts, { definitions: 1, theorems: 2, proved: 0, missingAxiomData: 1, total: 3, generated: 1 });
  assert.equal(a.visibleCounts.definitions, 2);
  const directions = (parent) => hierarchy.bundles(parent).map(({ a, b, ab, ba }) => [a.path, b.path, ab, ba]);
  assert.deepEqual(directions(a), [["A.Left", "A.Right", 1, 1]]);
  assert.deepEqual(directions(hierarchy.root), [["A", "AB", 2, 0]]);

  const filtered = buildDeclarationHierarchy(entries.filter((entry) => declarationAllowed(entry, "definition")));
  assert.equal(filtered.find("A.Right"), null);
  assert.equal(filtered.find("A").visibleCounts.total, 1);
  assert.equal(filtered.bundles(filtered.root)[0].ab, 1);
});

test("camera selection, parent transitions, and reset keep the visible scope consistent", () => {
  const navigation = createMapNavigation(960, 670);
  const parent = { x: 480, y: 335, zoom: 3, radius: 140, children: [], points: [] };
  const child = { x: 420, y: 385, zoom: 9, radius: 25, children: [], points: [], parent };
  const sibling = { x: 540, y: 385, zoom: 9, radius: 25, children: [], points: [], parent };
  parent.children.push(child, sibling);
  const siblingPoint = { positions: new Map([[null, { x: 10, y: 10 }], [parent, { x: 540, y: 385 }]]) };
  navigation.open(child, false);
  assert.deepEqual(navigation.pointOnScreen(siblingPoint), navigation.screen(540, 385));
  const point = { x: child.x, y: child.y, region: child,
    positions: new Map([[child, { x: child.x, y: child.y }]]) };
  navigation.select(point);
  assert.equal(navigation.selected, point);
  assert.deepEqual(navigation.pointOnScreen(point), [480, 335]);
  assert.equal(navigation.zoom(1 / 1.5), true);
  assert.equal(navigation.active, parent);
  assert.equal(navigation.selected, null);
  assert.equal(navigation.zoom(1 / 1.5), false);
  navigation.step(0);
  navigation.step(210);
  assert.equal(navigation.animating, true);
  navigation.pan(30, 0);
  assert.equal(navigation.animating, false);
  navigation.zoom(0.01, undefined, undefined, false);
  assert.equal(navigation.active, null);
  assert.deepEqual(navigation.view, { x: 480, y: 335, zoom: 1 });
});

test("reset animates from the current camera back to the whole map", () => {
  const navigation = createMapNavigation(960, 670);
  navigation.open({ x: 100, y: 120, zoom: 12, radius: 20, children: [] }, false);
  const start = { ...navigation.view };
  navigation.reset(true);
  assert.equal(navigation.active, null);
  assert.deepEqual(navigation.view, start);
  navigation.step(100);
  navigation.step(310);
  assert.ok(navigation.view.zoom > 1 && navigation.view.zoom < start.zoom);
  const midway = { ...navigation.view };
  navigation.reset(true);
  assert.deepEqual(navigation.view, midway);
  navigation.step(520);
  assert.equal(navigation.animating, false);
  assert.deepEqual(navigation.view, { x: 480, y: 335, zoom: 1 });
});

test("zoom keeps the cursor anchored and camera completion is deterministic", () => {
  const navigation = createMapNavigation(960, 670);
  navigation.zoom(2, 800, 150);
  assert.deepEqual(navigation.screen(800, 150), [800, 150]);
  navigation.open({ x: 100, y: 120, zoom: 12, radius: 20, children: [] }, true);
  navigation.step(10);
  navigation.step(430);
  assert.equal(navigation.animating, false);
  assert.deepEqual(navigation.screen(100, 120), [480, 335]);
});

test("home and nested modules share layout, bundles and hit targets at every zoom", () => {
  for (const width of [360, 960, 1600]) {
    const hierarchy = buildDeclarationHierarchy([
      { name: "a", module: "A.Big", dependencies: ["b", "c"] },
      { name: "b", module: "A.Small" },
      { name: "c", module: "B" },
      { name: "d", module: "A.Big" },
      { name: "e", module: "A.Big" },
    ]);
    const scene = createMapScene(hierarchy, width, 670);
    const nav = createMapNavigation(width, 670);
    const home = scene.frame(nav);
    const a = scene.region("A");
    const centers = home.labels.map(({ x, y }) => nav.screen(x, y));
    assert.equal(home.labels[0], a);
    assert.equal(home.bundles.length, 1);
    const center = nav.screen(a.x, a.y);
    assert.equal(home.target(...center).region, a);
    assert.equal(home.touchTarget(...center, 1, 1).region, a);
    nav.zoom(2, ...center, false);
    assert.equal(scene.frame(nav).bundles, home.bundles);
    assert.equal(scene.frame(nav).target(...nav.screen(a.x, a.y)).point, a.points[0]);
    nav.open(a, false);
    const nested = scene.frame(nav);
    assert.equal(nested.bundles.length, 1);
    assert.equal(nested.bundles[0].a, scene.region("A.Big"));
    assert.ok(nested.labels[0].radius > nested.labels[1].radius);
    nested.labels.forEach((region, index) => {
      const pos = nav.screen(region.x, region.y);
      assert.ok(pos.every((v, i) => Math.abs(v - centers[index][i]) < 1e-8));
      if (region.points.length > 1) assert.equal(nested.target(...pos).region, region);
      else assert.equal(nested.target(...pos).point, region.points[0]);
    });
    nav.zoom(1 / 1.5, undefined, undefined, false);
    assert.equal(nav.active, null);
    assert.equal(scene.frame(nav).bundles, home.bundles);
  }
});

test("direct declarations are selectable only in their own scope including home", () => {
  const hierarchy = buildDeclarationHierarchy([
    { name: "root", module: "LeanCondensedMatter" },
    { name: "child", module: "A" },
    { name: "other", module: "A.B" },
  ]);
  const scene = createMapScene(hierarchy, 960, 670);
  const nav = createMapNavigation(960, 670);
  for (const name of ["root", "child"]) {
    const point = scene.point(name);
    if (point.region) nav.open(point.region, false);
    const frame = scene.frame(nav);
    const pos = frame.pointOnScreen(point);
    assert.equal(frame.target(...pos).point, point);
    nav.select(point);
    assert.deepEqual(nav.pointOnScreen(point), [480, 335]);
    assert.equal(nav.active, point.region);
  }
  assert.ok(!scene.frame(nav).points.includes(scene.point("root")));
});

test("whole map defers nested point clouds until their scopes are viewed", () => {
  const hierarchy = buildDeclarationHierarchy([
    { name: "a", module: "A.Child.Deep.Leaf" },
    { name: "b", module: "A.Child.Deep.Leaf" },
    { name: "c", module: "A.Other" },
    { name: "d", module: "B" },
  ]);
  const scene = createMapScene(hierarchy, 960, 670);
  const nav = createMapNavigation(960, 670);
  const point = scene.point("a");
  const a = scene.region("A");
  const child = scene.region("A.Child");
  const deep = scene.region("A.Child.Deep");
  assert.equal(point.positions.size, 2);
  assert.ok(point.positions.has(null));
  assert.ok(point.positions.has(point.region));
  assert.ok(!point.positions.has(a));
  assert.ok(!point.positions.has(child));
  const home = nav.pointOnScreen(point);
  nav.open(a, false);
  assert.ok(scene.frame(nav).points.includes(point));
  assert.ok(point.positions.has(a));
  assert.ok(!point.positions.has(child));
  nav.open(deep, false);
  assert.ok(nav.pointOnScreen(point).every(Number.isFinite));
  assert.ok(point.positions.has(deep));
  assert.ok(!point.positions.has(child));
  nav.reset(false);
  assert.deepEqual(nav.pointOnScreen(point), home);
  nav.select(point);
  assert.deepEqual(nav.pointOnScreen(point), [480, 335]);
});

test("off-centre modules and their dots follow a direct screen path in both directions", () => {
  const nav = createMapNavigation(960, 670);
  const region = { x: 820, y: 590, zoom: 16 };
  const dot = { positions: new Map([[null, { x: 825, y: 585 }], [region, { x: 817, y: 593 }]]) };
  const position = () => [...nav.screen(region.x, region.y), ...nav.pointOnScreen(dot)];
  const start = position();
  const end = [480, 335, 432, 383];
  for (const reverse of [false, true]) {
    if (reverse) nav.reset(true);
    else nav.open(region, true);
    for (let time = 0; time <= 420; time += 15) {
      nav.step(time);
      const current = position();
      const progress = (current[0] - start[0]) / (end[0] - start[0]);
      assert.ok(progress >= 0 && progress <= 1);
      current.forEach((value, i) => assert.ok(Math.abs(value - start[i] - progress * (end[i] - start[i])) < 1e-8));
    }
    assert.deepEqual(position(), reverse ? start : end);
  }
});

test("back targets the saved parent viewport, including pan and zoom", () => {
  const nav = createMapNavigation(960, 670);
  const parent = { x: 400, y: 200, zoom: 3 };
  const child = { x: 440, y: 240, zoom: 16, parent };
  const saved = { x: 415, y: 223, zoom: 5 };
  nav.open(child, false);
  nav.open(parent, true, true, saved);
  nav.step(0);
  assert.deepEqual(nav.screen(child.x, child.y), [480, 335]);
  nav.step(210);
  const [x, y] = nav.screen(child.x, child.y);
  assert.ok(Math.abs(x - 542.5) < 1e-8 && Math.abs(y - 377.5) < 1e-8);
  nav.step(420);
  assert.deepEqual(nav.view, saved);
  assert.equal(nav.active, parent);
});
