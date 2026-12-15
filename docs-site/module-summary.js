import { declarationAllowed, DEFINITION_KINDS } from "./declaration-model.js";
import { PROJECT_NAME } from "./declaration-hierarchy.js";

export function summaryCounts(buckets, kind = "*", generated = false) {
  const result = { total: 0, definitions: 0, theorems: 0, proved: 0, missingAxiomData: 0 };
  for (const bucket of buckets) {
    if (!declarationAllowed(bucket, kind, generated)) continue;
    result.total += bucket.total;
    if (DEFINITION_KINDS.has(bucket.kind)) result.definitions += bucket.total;
    if (bucket.kind === "theorem") result.theorems += bucket.total;
    result.proved += bucket.proved;
    result.missingAxiomData += bucket.missingAxiomData;
  }
  return result;
}

// The home map is a level-of-detail view: one mark per top-level module,
// independent of the number of declarations.
export function layoutModuleSummary(groups, kind = "*", generated = false, maxColumns = 3) {
  const visible = groups.map((group) => ({
    module: group.module,
    label: group.module === PROJECT_NAME ? "Project root" :
      group.module.startsWith(PROJECT_NAME + ".")
        ? group.module.slice(PROJECT_NAME.length + 1) : group.module,
    counts: summaryCounts(group.counts, kind, generated),
  })).filter((group) => group.counts.total > 0)
    .sort((a, b) => b.counts.total - a.counts.total || a.module.localeCompare(b.module));
  const columns = Math.min(maxColumns, Math.max(1, visible.length));
  const cellWidth = 220;
  const cellHeight = 184;
  const rows = Math.max(1, Math.ceil(visible.length / columns));
  const maximum = visible[0]?.counts.total ?? 1;
  const nodes = visible.map((group, index) => {
    const row = Math.floor(index / columns);
    const rowSize = Math.min(columns, visible.length - row * columns);
    return {
      ...group,
      x: (columns - rowSize) * cellWidth / 2 + (index % columns + .5) * cellWidth,
      y: row * cellHeight + 72,
      radius: 62 * Math.sqrt(group.counts.total / maximum),
    };
  });
  return { width: columns * cellWidth, height: rows * cellHeight, nodes };
}

function element(tag, className, text = "") {
  const node = document.createElement(tag);
  node.className = className;
  node.textContent = text;
  return node;
}

function svg(tag, attrs, text) {
  const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, String(value));
  if (text !== undefined) node.textContent = text;
  return node;
}

export function renderModuleSummary(groups, { kind, generated, onOpen }) {
  const section = element("section", "module-summary");
  section.append(element("h2", "", "Whole declaration map"));
  const totals = summaryCounts(groups.flatMap((group) => group.counts), kind, generated);
  const description = element("p", "module-description",
    totals.total + " declarations · " + totals.definitions + " definitions · " +
    totals.theorems + " theorems · " + totals.proved + " proved");
  if (totals.missingAxiomData) description.append(" · " + totals.missingAxiomData + " without axiom data");
  section.append(description, element("p", "control-help",
    "Each circle represents a module; its area is proportional to the number of matching declarations. Open a module to see individual declarations."));
  if (!totals.total) {
    section.append(element("p", "muted", "No declarations match these filters."));
    return { nodes: [section], mount() {}, dispose() {} };
  }
  const map = svg("svg", {
    class: "aggregate-declaration-map", role: "group", "aria-label": "Whole declaration map by module" });
  const narrow = window.matchMedia("(max-width: 600px)");
  function draw() {
    const { width, height, nodes } = layoutModuleSummary(groups, kind, generated, narrow.matches ? 2 : 3);
    map.setAttribute("viewBox", `0 0 ${width} ${height}`);
    const focused = map.contains(document.activeElement) ? document.activeElement.getAttribute("data-module") : null;
    map.replaceChildren();
    for (const { module, label, counts, x, y, radius } of nodes) {
      const accessible = `${label}: ${counts.total} declarations, ${counts.theorems} theorems, ${counts.definitions} definitions. Open module.`;
      const node = svg("g", { class: "aggregate-map-module", tabindex: 0, role: "button",
        "aria-label": accessible, "data-module": module });
      node.append(svg("title", {}, accessible),
        svg("rect", { class: "aggregate-map-hit", x: x - 104, y: y - 70, width: 208, height: 180, rx: 8 }),
        svg("circle", { class: "aggregate-map-circle", cx: x, cy: y, r: radius }),
        svg("text", { x, y: y + 89, class: "aggregate-map-label" }, label),
        svg("text", { x, y: y + 106, class: "aggregate-map-count" }, counts.total.toLocaleString("en")));
      const open = () => onOpen(module);
      node.addEventListener("click", open);
      node.addEventListener("keydown", (event) => {
        if (event.key !== "Enter" && event.key !== " ") return;
        event.preventDefault();
        open();
      });
      map.append(node);
      if (module === focused) node.focus({ preventScroll: true });
    }
  }
  draw();
  section.append(map);
  return {
    nodes: [section],
    mount() { narrow.addEventListener("change", draw); },
    dispose() { narrow.removeEventListener("change", draw); },
  };
}
