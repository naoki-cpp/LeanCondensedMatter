// Orthographic illustration of 2 - cos(x) - cos(y). The gold y=0 slice
// has the shape of the one-dimensional dispersion in the linked notes.
function dispersion(svg) {
  function point(x, y) {
    const z = 2 - Math.cos(Math.PI * x) - Math.cos(Math.PI * y);
    return [270 + 161 * x - 87 * y, 292 + 37 * x + 58 * y - 44 * z]
      .map(v => v.toFixed(1)).join(",");
  }
  function draw(tag, attributes) {
    const node = document.createElementNS(svg.namespaceURI, tag);
    for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value);
    svg.append(node);
  }
  const samples = Array.from({ length: 81 }, (_, i) => i / 40 - 1);
  for (let i = 0; i <= 40; i++) {
    const t = i / 20 - 1;
    for (const line of [x => point(x, t), y => point(t, y)]) {
      draw("polyline", { points: samples.map(line).join(" "), stroke: "#91ddbc",
        "stroke-opacity": i % 5 ? .38 : .84, "stroke-width": i % 5 ? .8 : 1.15 });
    }
  }
  draw("polyline", { points: samples.map(x => point(x, 0)).join(" "), stroke: "#ffda8f", "stroke-width": 3 });
  for (let i = -4; i <= 4; i++) {
    const [cx, cy] = point(i / 4, 0).split(",");
    draw("circle", { cx, cy, r: 4, fill: "#ffda8f", stroke: "#16332e", "stroke-width": 1.5 });
  }
}

export function trackProgress(targets) {
  const steps = targets.flatMap(target => target.milestones);
  return { total: steps.length, proved: steps.filter(step => step.status === "proved").length };
}

function text(tag, content) {
  const element = document.createElement(tag);
  element.textContent = content;
  return element;
}

export async function renderHome(main) {
  dispersion(main.querySelector("figure svg"));
  const summary = main.querySelector(".home-summary");
  try {
    const response = await fetch(new URL("./roadmap.json", import.meta.url), { cache: "no-cache" });
    if (!response.ok) throw new Error("Roadmap unavailable");
    const { tracks, targets } = await response.json();
    const overall = trackProgress(targets);
    summary.textContent = targets.length + " research targets · " + overall.proved + " of " +
      overall.total + " milestones proved. Some targets span multiple tracks.";
    const list = main.querySelector(".home-tracks");
    for (const [key, track] of Object.entries(tracks)) {
      const { proved, total } = trackProgress(targets.filter(target => target.tracks.includes(key)));
      const row = document.createElement("a");
      row.href = "?view=roadmap&track=" + encodeURIComponent(key);
      const progress = text("span", proved + " / " + total + " proved");
      const bar = document.createElement("progress");
      bar.max = total || 1;
      bar.value = proved;
      bar.setAttribute("aria-hidden", "true");
      progress.append(bar);
      const arrow = text("span", "↗");
      arrow.setAttribute("aria-hidden", "true");
      row.append(text("small", key), text("h3", track.name), text("p", track.scope), progress, arrow);
      list.append(row);
    }
  } catch {
    summary.textContent = "Research progress is temporarily unavailable.";
  }
}
