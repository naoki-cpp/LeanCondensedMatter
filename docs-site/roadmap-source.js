const documents = new Map();

export function documentPath(path) {
  return path.split("#")[0].replace(/\/$/, ".lean");
}

export function readSection(source, path) {
  const anchor = path.split("#")[1];
  if (documentPath(path).endsWith(".lean")) source = source.match(/\/\-!([\s\S]*?)\-\//)?.[1] ?? "";
  const lines = source.replaceAll("\r", "").split("\n");
  const start = lines.findIndex(line => /^#+ /.test(line) && (!anchor ||
    line.replace(/^#+ /, "").trim().toLowerCase().replace(/[^\p{L}\p{N}_ -]/gu, "").replaceAll(" ", "-") === decodeURIComponent(anchor)));
  if (start < 0) return null;
  const heading = lines[start].replace(/^#+ /, "");
  const depth = lines[start].indexOf(" ");
  const body = [];
  let code = false;
  for (const line of lines.slice(start + 1)) {
    if (line.startsWith("```")) code = !code;
    if (!code && /^#+ /.test(line) && line.indexOf(" ") <= depth) break;
    body.push(line);
  }
  return { heading, text: body.join("\n").trim() };
}

export async function loadSection(path) {
  const file = documentPath(path);
  if (!documents.has(file)) {
    const url = "https://raw.githubusercontent.com/naoki-cpp/LeanCondensedMatter/main/" + file;
    documents.set(file, fetch(url).then(response => {
      if (!response.ok) throw new Error("Source unavailable");
      return response.text();
    }).catch(error => {
      documents.delete(file);
      throw error;
    }));
  }
  return readSection(await documents.get(file), path);
}
