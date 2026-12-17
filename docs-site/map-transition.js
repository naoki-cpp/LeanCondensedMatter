import { canAnimateCamera, CAMERA_DURATION } from "./map-zoom.js";

export function moduleTransform(circle, stage) {
  const x = circle.left + circle.width / 2 - stage.left - stage.width / 2;
  const y = circle.top + circle.height / 2 - stage.top - stage.height / 2;
  const scale = Math.min(1, circle.width / Math.hypot(stage.width, stage.height));
  return { x, y, scale };
}

function zoomFrames(circle, box) {
  const { x, y, scale } = moduleTransform(circle, box);
  return [
    { transform: `translate(${x}px, ${y}px) scale(${scale})`, opacity: .2 },
    { transform: "translate(0px, 0px) scale(1)", opacity: 1 },
  ];
}

const timing = { duration: CAMERA_DURATION, easing: "cubic-bezier(.25,.7,.25,1)" };

export function returnToModuleDisk(outgoing, canvas, mark) {
  if (!outgoing?.animate || !mark || !canvas.clientWidth || !canAnimateCamera()) return;
  const circle = mark.getBoundingClientRect();
  if (!circle.width) return;
  const stage = canvas.parentElement;
  // Reuse the painted pixels without copying the catalog or rebuilding its scene.
  outgoing.style.pointerEvents = "none";
  outgoing.setAttribute("aria-hidden", "true");
  outgoing.tabIndex = -1;
  outgoing.style.zIndex = "2";
  outgoing.style.background = "var(--graph-bg)";
  stage.append(outgoing);
  const motion = outgoing.animate(zoomFrames(circle, canvas.getBoundingClientRect()), { ...timing, direction: "reverse" });
  const events = ["pointerdown", "keydown", "wheel"];
  const interrupt = () => motion.cancel();
  for (const event of events) stage.addEventListener(event, interrupt, true);
  motion.onfinish = motion.oncancel = () => {
    outgoing.remove();
    for (const event of events) stage.removeEventListener(event, interrupt, true);
  };
}

// Keep the original disk still until the new scene can zoom in one motion.
export function beginModuleTransition(mark) {
  if (!mark?.animate || !canAnimateCamera()) return;
  return {
    capture() {
      const rect = mark.getBoundingClientRect();
      if (!rect.width) return;
      const background = mark.style.background;
      return (overview) => {
        const target = overview.querySelector(".research-map-stage");
        const canvas = target?.querySelector("canvas");
        if (!canvas?.clientWidth || !canAnimateCamera()) return;
        const box = canvas.getBoundingClientRect();
        const frames = zoomFrames(rect, box);
        const disk = document.createElement("i");
        disk.setAttribute("aria-hidden", "true");
        const size = Math.hypot(box.width, box.height);
        Object.assign(disk.style, {
          position: "absolute", pointerEvents: "none", background, borderRadius: "50%",
          width: size + "px", height: size + "px",
          left: (box.width - size) / 2 + "px", top: (box.height - size) / 2 + "px",
        });
        target.prepend(disk);
        const fade = disk.animate([
          { transform: frames[0].transform, opacity: 1 }, { transform: frames[1].transform, opacity: 0 },
        ], timing);
        fade.onfinish = fade.oncancel = () => disk.remove();
        const zoom = canvas.animate(frames, timing);
        const animations = [zoom, fade];
        for (const label of target.querySelectorAll(".research-map-region")) {
          animations.push(label.animate([{ opacity: 0 }, { opacity: 0, offset: .45 }, { opacity: 1 }], timing));
        }
        // End the visual transform before handling input in map coordinates.
        const interrupt = () => animations.forEach(animation => animation.cancel());
        const events = ["pointerdown", "keydown", "wheel"];
        for (const event of events) overview.addEventListener(event, interrupt, true);
        zoom.onfinish = zoom.oncancel = () => {
          for (const event of events) overview.removeEventListener(event, interrupt, true);
        };
      };
    },
  };
}
