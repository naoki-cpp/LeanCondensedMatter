// Use touch distances directly. Single-finger page scrolling stays native.
export function bindPinchZoom(surface, cancelDrag, zoom) {
  let previous = 0;
  let pinching = false;
  let suppressTap = false;
  function distance([a, b]) {
    return Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY);
  }
  function update(event) {
    const fingers = Array.from(event.touches);
    if (!pinching && fingers.length >= 2) {
      pinching = suppressTap = true;
      cancelDrag();
    }
    if (!pinching) return;
    if (event.cancelable) event.preventDefault();
    if (fingers.length === 2) {
      const next = distance(fingers);
      if (previous && next && event.type === "touchmove") {
        const [a, b] = fingers;
        zoom(next / previous, (a.clientX + b.clientX) / 2, (a.clientY + b.clientY) / 2);
      }
      previous = next;
    } else previous = 0;
    if (!fingers.length) pinching = false;
  }
  for (const type of ["touchstart", "touchmove", "touchend", "touchcancel"]) {
    surface.addEventListener(type, update, { capture: true, passive: false });
  }
  surface.addEventListener("pointerdown", () => {
    if (!pinching) suppressTap = false;
  }, true);
  surface.addEventListener("click", event => {
    if (!suppressTap || !event.detail) return;
    event.preventDefault();
    event.stopImmediatePropagation();
  }, true);
}
