const BASE_URL = "https://raw.githubusercontent.com/naoki-cpp/LeanCondensedMatter/graph-data/";

function decodeSearchIndex(index) {
  if (!index || index.version !== 1 || !Array.isArray(index.moduleNames) ||
      !index.moduleNames.every((name) => typeof name === "string") ||
      !Array.isArray(index.entries)) {
    throw new Error("invalid declaration search index");
  }
  const names = new Set();
  return index.entries.map((row) => {
    if (!Array.isArray(row) || (row.length !== 4 && row.length !== 5)) {
      throw new Error("invalid declaration search row");
    }
    const [name, moduleId, kind, generated, docString] = row;
    if (typeof name !== "string" || names.has(name) ||
        !Number.isInteger(moduleId) || moduleId < 0 || moduleId >= index.moduleNames.length ||
        typeof kind !== "string" || typeof generated !== "boolean" ||
        (row.length === 5 && typeof docString !== "string")) {
      throw new Error("invalid declaration search row");
    }
    names.add(name);
    return { name, module: index.moduleNames[moduleId], kind, generated,
      ...(docString === undefined ? {} : { docString }) };
  });
}

export function createCatalogData(fetchData = (...args) => fetch(...args), base = BASE_URL) {
  const requests = new Map();
  let searchRequest;

  function search() {
    if (!searchRequest) {
      searchRequest = fetchData(base + "declaration-search.json", { cache: "no-cache" })
        .then(async (response) => {
          if (!response.ok) throw new Error("failed to load declaration search: " + response.status);
          const index = await response.json();
          return decodeSearchIndex(index);
        }).catch((error) => {
          searchRequest = undefined;
          throw error;
        });
    }
    return searchRequest;
  }

  async function overview() {
    const response = await fetchData(base + "module-summary.json", { cache: "no-cache" });
    if (!response.ok) throw new Error("failed to load module summary: " + response.status);
    const data = await response.json();
    if (!data || data.version !== 1 || !Array.isArray(data.groups) ||
        !data.groups.every((group) => group && typeof group.module === "string" &&
          Array.isArray(group.counts) && group.counts.every((row) =>
            row && typeof row.kind === "string" && typeof row.generated === "boolean" &&
            ["total", "proved", "missingAxiomData"].every((key) =>
              Number.isSafeInteger(row[key]) && row[key] >= 0)))) {
      throw new Error("invalid module summary");
    }
    if (typeof data.directoryPath !== "string" ||
        !/^declaration-directories\/[a-f0-9]{64}\.json$/u.test(data.directoryPath)) {
      throw new Error("invalid declaration directory path");
    }
    if (!data.groups.length || !data.groups.every((group) =>
        typeof group.path === "string" && /^declaration-regions\/[a-f0-9]{64}\.json$/u.test(group.path))) {
      throw new Error("invalid declaration region paths");
    }
    if (data.sourceCommit !== undefined &&
        (typeof data.sourceCommit !== "string" || !/^[0-9a-f]{40}$/u.test(data.sourceCommit))) {
      throw new Error("invalid catalog source commit");
    }
    return data.groups.map((group) => ({
      ...group, directoryPath: data.directoryPath, sourceCommit: data.sourceCommit,
    }));
  }

  async function directory(path) {
    return decodeSearchIndex(await loadShard(path, "declaration-directories"));
  }

  async function region(group) {
    const index = await loadShard(group.path, "declaration-regions");
    if (index.version !== 1 || index.region !== group.module ||
        !Array.isArray(index.names) || !index.names.every((name) => typeof name === "string") ||
        !Array.isArray(index.moduleNames) || !index.moduleNames.every((name) => typeof name === "string") ||
        !Array.isArray(index.declarations) || !index.modules || !index.statementModules) {
      throw new Error("invalid declaration region");
    }
    const lookup = (array, id) => {
      if (!Number.isInteger(id) || id < 0 || id >= array.length) {
        throw new Error("invalid region reference");
      }
      return array[id];
    };
    const reference = (id) => lookup(index.names, id);
    const rows = index.declarations.map((row) => {
      const module = lookup(index.moduleNames, row.module);
      if (!(module === group.module || module.startsWith(group.module + ".")) ||
          !/^declaration-statements\/[a-f0-9]{64}\.json$/u.test(index.statementModules[module])) {
        throw new Error("invalid declaration region owner");
      }
      const typeDependencies = (row.typeDependencies ?? []).map(reference);
      const valueDependencies = (row.valueDependencies ?? []).map(reference);
      return { ...row, name: reference(row.name), module, sourceCommit: group.sourceCommit,
        sourceFile: Object.hasOwn(row, "sourceFile") ? row.sourceFile : module.replaceAll(".", "/") + ".lean",
        typeDependencies, valueDependencies,
        dependencies: [...new Set([...typeDependencies, ...valueDependencies])].sort(),
        dependents: (row.dependents ?? []).map(reference),
        compiledConsumers: (row.compiledConsumers ?? []).map(reference),
        directWrapperOf: row.directWrapperOf == null ? null : reference(row.directWrapperOf),
        // Bind statement paths to the region snapshot.
        detailShard: index.modules[module] ?? null,
        originalShard: index.statementModules[module],
      };
    });
    if (new Set(rows.map((row) => row.name)).size !== rows.length) {
      throw new Error("duplicate declaration in region");
    }
    return rows;
  }

  function shardPath(entry) {
    return entry.detailShard ?? null;
  }

  function textShardPath(entry) {
    return entry.originalShard ?? null;
  }

  function hasDeferredStatement(entry) {
    return Boolean(textShardPath(entry)) ||
      (!Object.hasOwn(entry, "structuredStatement") && Boolean(shardPath(entry)));
  }

  async function loadShard(path, directory) {
    if (typeof path !== "string" || !path.startsWith(directory + "/") ||
        !/^[a-f0-9]{64}\.json$/u.test(path.slice(directory.length + 1))) {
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
    return requests.get(path);
  }

  async function statement(entry) {
    if (Object.hasOwn(entry, "structuredStatement") || !shardPath(entry)) {
      return entry.structuredStatement ?? null;
    }
    const rows = await loadShard(shardPath(entry), "declaration-details");
    return Object.hasOwn(rows, entry.name) ? rows[entry.name] : null;
  }

  async function originalStatement(entry) {
    if (!textShardPath(entry)) return entry.statement;
    const path = textShardPath(entry);
    const rows = await loadShard(path, "declaration-statements");
    if (!Object.hasOwn(rows, entry.name) || typeof rows[entry.name] !== "string") {
      requests.delete(path);
      throw new Error("original Lean statement is missing");
    }
    return rows[entry.name];
  }

  async function presentation(entry) {
    const [original, structured] = await Promise.all([
      originalStatement(entry),
      statement(entry).then((value) => ({ value, unavailable: false }),
        () => ({ value: null, unavailable: true })),
    ]);
    return { statement: original, structuredStatement: structured.value,
      structuredUnavailable: structured.unavailable };
  }

  return { overview, search, directory, region, hasDeferredStatement, statement, presentation };
}

export const catalogData = createCatalogData();
