import { canAnimateCamera, CAMERA_DURATION } from "./map-zoom.js";

export function moduleTransform(circle, stage) {
  const x = circle.left + circle.width / 2 - stage.left - stage.width / 2;
  const y = circle.top + circle.height / 2 - stage.top - stage.height / 2;
  const scale = Math.min(1, circle.width / Math.hypot(stage.width, stage.height));
  return { x, y, scale };
}

// Only the selected mark moves while its region loads. Sample its current
// position just before the overview is replaced, even on a cache hit.
export function beginModuleTransition(stage, mark) {
  if (!mark?.animate || !canAnimateCamera()) return;
  const { x, y } = moduleTransform(mark.getBoundingClientRect(), stage.getBoundingClientRect());
  const motion = mark.animate([
    { transform: "translate(-50%, -50%)" },
    { transform: `translate(-50%, -50%) translate(${-x * .35}px, ${-y * .35}px) scale(1.6)` },
  ], { duration: 320, easing: "ease-out", fill: "forwards" });
  return {
    cancel() { motion.cancel(); },
    capture() {
      const rect = mark.getBoundingClientRect();
      if (!rect.width) return;
      const background = mark.style.background;
      return (overview) => {
        const target = overview.querySelector(".research-map-stage");
        const canvas = target?.querySelector("canvas");
        if (!canvas?.clientWidth || !canAnimateCamera()) return;
        const box = canvas.getBoundingClientRect();
        const { x, y, scale } = moduleTransform(rect, box);
        const timing = { duration: CAMERA_DURATION, easing: "cubic-bezier(.25,.7,.25,1)" };
        const start = `translate(${x}px, ${y}px) scale(${scale})`;
        const end = "translate(0px, 0px) scale(1)";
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
          { transform: start, opacity: 1 }, { transform: end, opacity: 0 },
        ], timing);
        fade.onfinish = fade.oncancel = () => disk.remove();
        const zoom = canvas.animate([
          { transform: start, opacity: .2 }, { transform: end, opacity: 1 },
        ], timing);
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
