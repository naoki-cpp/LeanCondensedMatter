function score(entry, query, terms) {
  const name = entry.name.toLowerCase();
  const base = name.slice(name.lastIndexOf(".") + 1);
  if (name === query) return 0;
  if (base === query) return 1;
  if (name.startsWith(query)) return 2;
  if (base.startsWith(query)) return 3;
  if (base.includes(query)) return 4;
  if (name.includes(query)) return 5;
  if (terms.every((term) => base.includes(term))) return 6;
  if (terms.every((term) => name.includes(term))) return 7;

  const moduleName = entry.module.toLowerCase();
  const outsideBase = terms.filter((term) => !base.includes(term));
  const outsideName = outsideBase.filter((term) => !name.includes(term));
  const remaining = outsideName.filter((term) => !moduleName.includes(term));
  // Prefer matches requiring fewer terms from the module, then the namespace.
  const penalty = outsideName.length + outsideBase.length / (terms.length + 1);
  if (!remaining.length) return 8 + penalty;
  const docs = (entry.docString ?? "").toLowerCase();
  return remaining.every((term) => docs.includes(term)) ? 9 + terms.length + penalty : null;
}

export function searchCatalog(entries, query, limit) {
  const needle = query.trim().toLowerCase();
  if (!needle) return [];
  const terms = needle.split(/\s+/);
  const ranked = [];
  for (const entry of entries) {
    const rank = score(entry, needle, terms);
    if (rank !== null) ranked.push({ entry, rank });
  }
  ranked.sort((a, b) => a.rank - b.rank
    || Number(a.entry.name.startsWith("_private.")) - Number(b.entry.name.startsWith("_private."))
    || a.entry.name.localeCompare(b.entry.name));
  return ranked.slice(0, limit).map(({ entry }) => entry);
}
