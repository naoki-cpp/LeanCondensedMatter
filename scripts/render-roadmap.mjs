import { readSection, documentPath } from "../docs-site/roadmap-source.js";
import { readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

export function markdown({ tracks, statuses, targets }) {
  const lines = [
    "# Roadmap", "",
    "<!-- Generated from docs-site/roadmap.json by node scripts/render-roadmap.mjs. -->", "",
    "Formalization targets and current status. Detailed ownership and open problems live in the per-track",
    "roadmaps; major proved milestones are summarized in [`completed.md`](completed.md).", "",
    ...Object.entries(statuses).map(([id, meaning]) => `- \`${id}\` — ${meaning}`),
    "", "## Tracks", "",
    ...Object.entries(tracks).map(([id, track]) => `- **${id} · ${track.name}** — ${track.scope}`),
    "", "## Targets", "",
    "| Target | Track | Status | Details |",
    "|---|---|---|---|",
  ];
  for (const { title, tracks, milestones, details } of targets) {
    const status = milestones.map(m => `\`${m.status}\`${m.scope ? " — " + m.scope : ""}`).join("<br>");
    const href = details.path.startsWith("docs/") ? details.path.slice(5) : "../" + details.path;
    const cells = [title, tracks.join("/"), status, `[${details.label}](${href})`];
    lines.push("| " + cells.map(cell => cell.replaceAll("|", "\\|")).join(" | ") + " |");
  }
  return lines.join("\n") + "\n";
}

// Index explicit code references and module links without loading the Lean environment.
function referenceNames(path, text) {
  const names = Array.from(text.matchAll(/`([\p{L}_][\p{L}\p{N}_'.!?]*)`/gu), ([, name]) => name)
    .filter(name => name.includes(".") || name.includes("_") || /[a-z][A-Z]/.test(name));
  const modules = Array.from((path + "\n" + text).matchAll(/LeanCondensedMatter\/([\w/]+)\.lean/g),
    ([, file]) => file.replaceAll("/", "."));
  return [...new Set([...names, ...modules])];
}

function preview(id, path, relevant) {
  if (!relevant) throw new Error("Missing roadmap summary for " + id + " at " + path);
  const bullet = relevant.split(/\n(?=- )/).find(line => line.startsWith("- **" + id));
  const paragraph = bullet?.replace(/^- .*?\*\*.*?\*\*\s*/, "") || relevant.split(/\n\s*\n/).find(block => !/^(#|\||~~~|[-*] |[\x60]{3})/.test(block)) || relevant.split(/\n- /)[0].replace(/^- /, "");
  const plain = paragraph.replace(/\[([^\]]+)\]\([^)]+\)/g, "$1").replace(/\*\*/g, "").replace(/\x60/g, "")
    .replace(/\s+/g, " ").trim();
  const limit = 195;
  if (plain.length <= limit) return plain;
  let excerpt = plain.slice(0, limit).replace(/\s+\S*$/, "");
  // Keep inline math intact for the same renderer used by the detail page.
  const start = excerpt.lastIndexOf("\\(");
  if (start > excerpt.lastIndexOf("\\)")) excerpt = excerpt.slice(0, start).trimEnd();
  return excerpt + "…";
}

export function roadmapNotes({ targets }, read = path => readFileSync(new URL("../" + path, import.meta.url), "utf8")) {
  const sources = new Map(), references = {}, summaries = {};
  for (const { id, details } of targets) {
    const file = documentPath(details.path);
    if (!sources.has(file)) sources.set(file, read(file));
    const source = sources.get(file);
    const text = readSection(source, details.path)?.text;
    const path = details.summaryAnchor ? file + "#" + details.summaryAnchor : details.path;
    summaries[id] = preview(id, path, path === details.path ? text : readSection(source, path)?.text);
    references[details.path] = referenceNames(file, text ?? "");
  }
  return { summaries, references };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const data = JSON.parse(readFileSync(new URL("../docs-site/roadmap.json", import.meta.url), "utf8"));
  for (const [kind, rows] of Object.entries(roadmapNotes(data))) {
    writeFileSync(new URL("../docs-site/roadmap-" + kind + ".json", import.meta.url), JSON.stringify(rows, null, 2) + "\n");
  }
  writeFileSync(new URL("../docs/roadmap.md", import.meta.url), markdown(data));
}
