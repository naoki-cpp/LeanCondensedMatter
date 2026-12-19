const rawBase = "https://raw.githubusercontent.com/naoki-cpp/LeanCondensedMatter/";
const requests = new Map();

export function repositorySourcePath(path, revision = "main") {
  return revision + "/" + path.split("/").map(encodeURIComponent).join("/");
}

// A page can share an in-flight load, but never a source at another revision.
export function loadRepositorySource(path, revision) {
  const key = repositorySourcePath(path, revision);
  if (!requests.has(key)) requests.set(key, fetch(rawBase + key, { cache: "no-store" })
    .then(response => {
      if (!response.ok) throw new Error("Source unavailable: " + response.status);
      return response.text();
    }).catch(error => {
      requests.delete(key);
      throw error;
    }));
  return requests.get(key);
}

// Skip preceding comments and strings; the module-document block can itself nest.
export function leanModuleDoc(source) {
  const outside = /--[^\n]*|r(#+)"[\s\S]*?"\1|"(?:\\[\s\S]|[^"\\])*"|\/-!?/gu;
  const edge = /\/-|-\//gu;
  for (let opener; (opener = outside.exec(source)); ) {
    if (!opener[0].startsWith("/-")) continue;
    const start = outside.lastIndex;
    edge.lastIndex = start;
    let depth = 1;
    let delimiter;
    while (depth && (delimiter = edge.exec(source))) depth += delimiter[0] === "/-" ? 1 : -1;
    if (depth) return "";
    if (opener[0] === "/-!") return source.slice(start, delimiter.index);
    outside.lastIndex = edge.lastIndex;
  }
  return "";
}
