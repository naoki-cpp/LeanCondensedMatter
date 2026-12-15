const BASE_URL = "https://raw.githubusercontent.com/naoki-cpp/LeanCondensedMatter/graph-data/";

function decodeCompactIndex(index) {
  const { moduleNames, declarations } = index;
  if (!Array.isArray(moduleNames) || !moduleNames.every((name) => typeof name === "string") ||
      !declarations.every((row) => row && typeof row.name === "string")) {
    throw new Error("invalid compact declaration index");
  }
  const names = declarations.map((row) => row.name);
  if (new Set(names).size !== names.length) throw new Error("duplicate declaration name");

  function reference(id, external = false) {
    if (external && typeof id === "string") return id;
    if (!Number.isInteger(id) || id < 0 || id >= names.length) {
      throw new Error("invalid declaration reference");
    }
    return names[id];
  }

  const rows = declarations.map((row) => {
    const module = moduleNames[row.module];
    if (!Number.isInteger(row.module) || typeof module !== "string") {
      throw new Error("invalid declaration module");
    }
    const typeIds = row.typeDependencies ?? [];
    const valueIds = row.valueDependencies ?? [];
    const dependencyIds = [...new Set([...typeIds, ...valueIds])].sort((a, b) => a - b);
    return {
      ...row, module,
      sourceFile: Object.hasOwn(row, "sourceFile") ? row.sourceFile : module.replaceAll(".", "/") + ".lean",
      typeDependencies: typeIds.map((id) => reference(id)),
      valueDependencies: valueIds.map((id) => reference(id)),
      dependencies: dependencyIds.map((id) => reference(id)),
      dependents: [],
      compiledConsumers: (row.compiledConsumers ?? []).map((id) => reference(id, true)),
      directWrapperOf: row.directWrapperOf == null ? null : reference(row.directWrapperOf, true),
    };
  });
  const byName = new Map(rows.map((row) => [row.name, row]));
  for (const row of rows) {
    for (const dependency of row.dependencies) byName.get(dependency).dependents.push(row.name);
  }
  return rows;
}

export function createCatalogData(fetchData = (...args) => fetch(...args), base = BASE_URL) {
  let modules = {};
  const requests = new Map();

  async function load() {
    let response = await fetchData(base + "declaration-index-v2.json", { cache: "no-cache" });
    if (response.status === 404) {
      response = await fetchData(base + "declaration-index.json", { cache: "no-cache" });
    }
    if (response.status === 404) {
      // During deployment the previous graph-data snapshot may still be published.
      const legacy = await fetchData(base + "declarations.json", { cache: "no-cache" });
      if (!legacy.ok) throw new Error("failed to load declaration catalog: " + legacy.status);
      modules = {};
      return legacy.json();
    }
    if (!response.ok) throw new Error("failed to load declaration index: " + response.status);
    const index = await response.json();
    if (![1, 2].includes(index.version) || !Array.isArray(index.declarations) ||
        !index.modules || typeof index.modules !== "object" || Array.isArray(index.modules)) {
      throw new Error("unsupported declaration index");
    }
    const declarations = index.version === 2 ? decodeCompactIndex(index) : index.declarations;
    modules = index.modules;
    return declarations;
  }

  function shardPath(entry) {
    return Object.hasOwn(modules, entry.module) ? modules[entry.module] : null;
  }

  function hasDeferredStatement(entry) {
    return !Object.hasOwn(entry, "structuredStatement") && Boolean(shardPath(entry));
  }

  async function statement(entry) {
    if (!hasDeferredStatement(entry)) return entry.structuredStatement ?? null;
    const path = shardPath(entry);
    if (!/^declaration-details\/[a-f0-9]{64}\.json$/u.test(path)) {
      throw new Error("invalid declaration detail path");
    }
    if (!requests.has(path)) {
      const request = fetchData(base + path, { cache: "force-cache" })
        .then((response) => {
          if (!response.ok) throw new Error("failed to load declaration details: " + response.status);
          return response.json();
        })
        .then((data) => {
          if (!data || typeof data !== "object" || Array.isArray(data)) {
            throw new Error("invalid declaration details");
          }
          return data;
        })
        .catch((error) => {
          requests.delete(path);
          throw error;
        });
      requests.set(path, request);
    }
    const rows = await requests.get(path);
    return Object.hasOwn(rows, entry.name) ? rows[entry.name] : null;
  }

  return { load, hasDeferredStatement, statement };
}

export const catalogData = createCatalogData();
