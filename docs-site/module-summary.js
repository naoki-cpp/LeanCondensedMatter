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

function element(tag, className, text = "") {
  const node = document.createElement(tag);
  node.className = className;
  node.textContent = text;
  return node;
}

export function renderModuleSummary(groups, { kind, generated, onOpen }) {
  const section = element("section", "module-summary");
  section.append(element("h2", "", "Declaration overview"));
  const totals = summaryCounts(groups.flatMap((group) => group.counts), kind, generated);
  const description = element("p", "module-description",
    totals.total + " declarations · " + totals.definitions + " definitions · " +
    totals.theorems + " theorems · " + totals.proved + " proved");
  if (totals.missingAxiomData) description.append(" · " + totals.missingAxiomData + " without axiom data");
  section.append(description, element("p", "control-help",
    "Open a module to explore its declarations, or search by declaration name."));
  const grid = element("div", "module-summary-grid");
  for (const group of groups) {
    const counts = summaryCounts(group.counts, kind, generated);
    if (!counts.total) continue;
    const button = element("button", "module-summary-group");
    button.type = "button";
    const label = group.module.startsWith(PROJECT_NAME + ".")
      ? group.module.slice(PROJECT_NAME.length + 1) : group.module;
    button.append(element("strong", "", label),
      element("small", "", counts.total + " declarations · " + counts.theorems + " theorems"));
    button.addEventListener("click", () => onOpen(group.module));
    grid.append(button);
  }
  if (!grid.childElementCount) grid.append(element("p", "muted", "No declarations match these filters."));
  const full = element("button", "focus-button", "Open full declaration map");
  full.type = "button";
  full.addEventListener("click", () => onOpen(PROJECT_NAME));
  section.append(grid, full);
  return { nodes: [section], mount() {}, dispose() {} };
}
