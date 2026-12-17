import { renderResearchMap } from "./research-map.js";
import { summaryCounts } from "./declaration-model.js";
import { PROJECT_NAME, modulePath } from "./declaration-hierarchy.js";

export { summaryCounts };

// Summary leaves carry counts only. Opening one delegates to the region loader.
export function summaryHierarchy(groups, kind = "*", generated = false, modules = []) {
  const children = new Map();
  for (const { module, counts } of groups) {
    const visibleCounts = summaryCounts(counts, kind, generated);
    if (!visibleCounts.total) continue;
    const name = module === PROJECT_NAME ? "Project root" : modulePath(module).join(".");
    children.set(module, { name, path: module, visibleCounts, aggregate: true });
  }
  // Use the already-loaded import index. No declaration regions are needed here.
  function owner(name) {
    const [project, field] = name.split(".");
    return field && children.get(project + "." + field);
  }
  for (const child of children.values()) child.imports = new Set();
  for (const entry of modules) {
    const from = owner(entry.name);
    if (!from) continue;
    for (const dependency of entry.dependencies) {
      const to = owner(dependency);
      if (to && from !== to) from.imports.add(to);
    }
  }
  const visibleCounts = summaryCounts(groups.flatMap(group => group.counts), kind, generated);
  const root = { name: PROJECT_NAME, children, declarations: [], visibleCounts };
  return { root, find: name => children.get(name), bundles: () => [] };
}

export function renderModuleSummary(groups, { kind, generated, modules, onOpen, frame }) {
  const map = renderResearchMap(summaryHierarchy(groups, kind, generated, modules), { onOpenModule: onOpen, frame });
  return { frame: map.frame, currentView: map.currentView, nodes: [map.element], mount: map.mount, dispose: map.dispose };
}
