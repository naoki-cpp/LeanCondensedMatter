import { modulePath } from "./declaration-hierarchy.js";
import { catalogData } from "./catalog-data.js";

export function resolveReferences(catalog, references) {
  const exact = new Map();
  const suffix = new Map();
  const modules = new Set();
  for (const entry of catalog) {
    if (entry.generated) continue;
    exact.set(entry.name, entry);
    modules.add(modulePath(entry.module).join("."));
    const parts = entry.name.split(".");
    for (let i = 1; i < parts.length; i++) {
      const key = parts.slice(i).join(".");
      suffix.set(key, suffix.has(key) ? null : entry);
    }
  }
  const byTarget = new Map();
  const byDeclaration = new Map();
  for (const [id, tokens] of Object.entries(references)) {
    const declarations = new Set();
    const regions = new Set();
    for (const token of tokens) {
      const entry = exact.get(token) ?? suffix.get(token);
      if (entry) declarations.add(entry);
      const module = modulePath(token).join(".");
      if (module && modules.has(module)) regions.add(module);
    }
    for (const entry of declarations) {
      if (!byDeclaration.has(entry.name)) byDeclaration.set(entry.name, []);
      byDeclaration.get(entry.name).push(id);
      regions.add(modulePath(entry.module).join("."));
    }
    byTarget.set(id, { declarations, regions });
  }
  return { byTarget, byDeclaration };
}

export function targetReferences(targets, index) {
  return Object.fromEntries(targets.map(({ id, details }) => [id, index[details.path] ?? []]));
}

async function json(file) {
  const response = await fetch(new URL(file, import.meta.url), { cache: "no-cache" });
  if (!response.ok) throw new Error("Roadmap unavailable");
  return response.json();
}

let roadmap;
export function loadRoadmap() {
  return roadmap ??= Promise.all([json("./roadmap.json"), json("./roadmap-references.json").catch(() => ({})),
    json("./roadmap-summaries.json").catch(() => ({}))])
    .then(([data, index, summaries]) => ({ ...data, summaries, references: targetReferences(data.targets, index) }));
}

const catalogs = new WeakMap();
let globalReferences;
export async function appendRoadmapLinks(container, name, catalog, scoped = false) {
  if (scoped) {
    globalReferences ??= Promise.all([loadRoadmap(), catalogData.search()])
      .then(([data, entries]) => resolveReferences(entries, data.references).byDeclaration)
      .catch(() => { globalReferences = undefined; return new Map(); });
  } else if (!catalogs.has(catalog)) {
    catalogs.set(catalog, loadRoadmap().then(data => resolveReferences(catalog, data.references).byDeclaration).catch(() => new Map()));
  }
  const ids = (await (scoped ? globalReferences : catalogs.get(catalog))).get(name);
  if (!ids || !container.isConnected) return;
  for (const id of ids) {
    const link = document.createElement("a");
    link.href = "?view=roadmap&target=" + encodeURIComponent(id);
    link.textContent = "Roadmap " + id;
    container.append(link);
  }
}
