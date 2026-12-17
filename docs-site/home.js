import { catalogData } from "./catalog-data.js";
import { loadRoadmap } from "./roadmap-links.js";
import { summaryCounts } from "./declaration-model.js";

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
    const { tracks, targets, references } = await loadRoadmap();
    const overall = trackProgress(targets);
    summary.textContent = targets.length + " research targets · " + overall.proved + " of " +
      overall.total + " milestones proved. Some targets span multiple tracks.";
    showResults(main, targets, references).catch(error => console.warn("Library highlights unavailable", error));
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

export function featuredResults(rows, references) {
  const cited = new Set(Object.values(references).flat());
  const score = row => Number(cited.has(row.name)) * 4 + Number(Boolean(row.docString)) * 2 +
    Number(row.dependents.length > 0);
  return rows.filter(row => !row.generated && row.kind === "theorem" && row.detailShard &&
    Array.isArray(row.axioms) && !row.axioms.includes("sorryAx"))
    .sort((a, b) => score(b) - score(a) || a.name.length - b.name.length);
}

async function showResults(main, targets, references) {
  const groups = await catalogData.overview();
  const counts = summaryCounts(groups.flatMap(group => group.counts));
  const stats = text("p", counts.definitions.toLocaleString("en") + " definitions · " +
    counts.proved.toLocaleString("en") + " proved theorems · " + targets.length + " research targets");
  stats.className = "home-library-counts";
  main.querySelector(".home-copy").append(stats);
  // Limit the optional preview to one small region, loaded near the research list.
  const group = groups.filter(group => summaryCounts(group.counts).proved)
    .sort((a, b) => summaryCounts(a.counts).total - summaryCounts(b.counts).total)[0];
  if (!group) return;
  const section = main.querySelector(".home-research");
  async function loadExamples() {
    const [{ buildStatementModel }, { renderTexMath }, rows] = await Promise.all([
      import("./statement-model.js"), import("./lean-math.js"), catalogData.region(group),
    ]);
    const examples = text("section", "");
    examples.className = "home-examples";
    examples.append(text("h2", "Selected theorems"));
    for (const row of featuredResults(rows, references).slice(0, 6)) {
      const data = await catalogData.statement(row);
      const result = buildStatementModel(data)?.conclusion;
      if (!result?.tex || !result.text) continue;
      const article = text("article", "");
      const link = text("a", row.name + " →");
      link.href = "?" + new URLSearchParams({ browse: row.module, declaration: row.name });
      article.append(link, text("small", "Conclusion · Open for assumptions and dependencies"));
      examples.append(article);
      if (!examples.isConnected) section.append(examples);
      renderTexMath(article, result.tex, result.text, { includeSource: false });
      if (examples.childElementCount === 3) break;
    }
  }
  const observer = new IntersectionObserver(entries => {
    if (!entries.some(entry => entry.isIntersecting)) return;
    observer.disconnect();
    loadExamples().catch(error => console.warn("Theorem previews unavailable", error));
  });
  observer.observe(section.querySelector(".home-tracks"));
}
