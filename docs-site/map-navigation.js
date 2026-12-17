import { cameraProgress } from "./map-zoom.js";

export function createMapNavigation(width, height) {
  const home = { x: width / 2, y: height / 2, zoom: 1 };
  let view = { ...home };
  let active = null;
  let selected = null;
  let previousScope = null;
  let transition = null;
  let blend = 1;

  function positionInScope(point, scope) {
    const position = (candidate) => point.positionForScope
      ? point.positionForScope(candidate) : point.positions.get(candidate);
    for (let candidate = scope; candidate; candidate = candidate.parent) {
      const located = position(candidate);
      if (located) return located;
    }
    return position(null);
  }

  function screen(x, y) {
    return [(x - view.x) * view.zoom + home.x, (y - view.y) * view.zoom + home.y];
  }

  function stop() {
    transition = null;
    blend = 1;
  }

  function setRegion(region) {
    previousScope = active;
    active = region;
    selected = null;
  }

  function open(region, animate, toParent = false, destination = region) {
    stop();
    setRegion(region);
    const { x, y, zoom } = destination;
    moveTo({ x, y, zoom }, animate, toParent);
  }

  function moveTo(target, animate, toParent = false) {
    if (animate && (view.x !== target.x || view.y !== target.y || view.zoom !== target.zoom)) {
      blend = 0;
      transition = { start: { ...view }, target, toParent };
    } else view = { ...target };
  }

  function reset(animate = false) {
    if (animate && transition?.target === home) return;
    stop();
    setRegion(null);
    moveTo(home, animate);
  }

  return {
    get view() { return view; },
    get active() { return active; },
    get selected() { return selected; },
    get animating() { return transition !== null; },
    get canPanTouch() { return view.zoom > (active?.zoom ?? 1) * 1.5; },
    screen,
    pointOnScreen(point) {
      const to = positionInScope(point, active);
      if (blend === 1) return screen(to.x, to.y);
      const from = positionInScope(point, previousScope);
      return screen(from.x + (to.x - from.x) * blend, from.y + (to.y - from.y) * blend);
    },
    open,
    stop,
    reset,
    restoreView({ x, y, zoom }) {
      stop();
      view = { x, y, zoom };
    },
    deselect() { selected = null; },
    magnify(x, y, factor, animate) {
      stop();
      previousScope = active;
      moveTo({
        x: view.x + (x - home.x) / view.zoom,
        y: view.y + (y - home.y) / view.zoom,
        zoom: Math.min(view.zoom * factor, 24 * (active?.zoom ?? 1)),
      }, animate);
    },
    select(point) {
      stop();
      setRegion(point.region);
      selected = point;
      view = { x: point.x, y: point.y, zoom: Math.max(point.region?.zoom ?? 1, previousScope === active ? view.zoom : 1) };
    },
    step(now) {
      if (!transition) return;
      transition.startedAt ??= now;
      const { start, target, startedAt } = transition;
      const eased = cameraProgress(now - startedAt);
      if (eased === 1) {
        view = { ...target };
        stop();
        return;
      }
      // Interpolate the screen transform, so scaling cannot first push an
      // off-centre target away. Use the same weights for changing point layouts.
      const zoom = (1 - eased) * start.zoom + eased * target.zoom;
      blend = eased * target.zoom / zoom;
      view = {
        x: start.x + (target.x - start.x) * blend,
        y: start.y + (target.y - start.y) * blend,
        zoom,
      };
    },
    pan(dx, dy, origin = view) {
      stop();
      view = { ...view, x: origin.x + dx / view.zoom, y: origin.y + dy / view.zoom };
    },
    zoom(factor, x = home.x, y = home.y, animate = true) {
      if (factor < 1 && transition?.toParent) return false;
      stop();
      const limit = Math.max(24 * (active?.zoom ?? 1), view.zoom);
      const next = Math.max(1, Math.min(limit, view.zoom * factor));
      if (factor < 1 && active && next <= active.zoom / 1.5 * (1 + Number.EPSILON)) {
        if (active.parent) open(active.parent, animate, true);
        else reset(animate);
        return true;
      }
      view = {
        x: view.x + (x - home.x) * (1 / view.zoom - 1 / next),
        y: view.y + (y - home.y) * (1 / view.zoom - 1 / next),
        zoom: next,
      };
      return true;
    },
  };
}
