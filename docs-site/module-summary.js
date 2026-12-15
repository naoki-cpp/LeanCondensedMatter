import { renderResearchMap } from "./research-map.js";
import { declarationAllowed, DEFINITION_KINDS } from "./declaration-model.js";
import { PROJECT_NAME, modulePath } from "./declaration-hierarchy.js";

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

// Summary leaves carry counts only. Opening one delegates to the region loader.
export function summaryHierarchy(groups, kind = "*", generated = false) {
  const children = new Map();
  for (const { module, counts } of groups) {
    const visibleCounts = summaryCounts(counts, kind, generated);
    if (!visibleCounts.total) continue;
    const name = module === PROJECT_NAME ? "Project root" : modulePath(module).join(".");
    children.set(module, { name, path: module, visibleCounts, aggregate: true });
  }
  const visibleCounts = summaryCounts(groups.flatMap(group => group.counts), kind, generated);
  const root = { name: PROJECT_NAME, children, declarations: [], visibleCounts };
  return { root, find: name => children.get(name), bundles: () => [] };
}

export function renderModuleSummary(groups, { kind, generated, onOpen, frame }) {
  const map = renderResearchMap(summaryHierarchy(groups, kind, generated), { onOpenModule: onOpen, frame });
  return { frame: map.frame, nodes: [map.element], mount: map.mount, dispose: map.dispose };
}
