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
export function references(data) {
  return Object.fromEntries(data.targets.map(({ details }) => {
    const path = documentPath(details.path);
    const source = readFileSync(new URL("../" + path, import.meta.url), "utf8");
    const text = readSection(source, details.path)?.text ?? "";
    const names = new Set();
    for (const [, name] of text.matchAll(/`([\p{L}_][\p{L}\p{N}_'.!?]*)`/gu)) {
      if (name.includes(".") || name.includes("_") || /[a-z][A-Z]/.test(name)) names.add(name);
    }
    for (const [, file] of (path + "\n" + text).matchAll(/LeanCondensedMatter\/([\w/]+)\.lean/g)) {
      names.add(file.replaceAll("/", "."));
    }
    return [details.path, [...names]];
  }));
}

export function summaries(data) {
  return Object.fromEntries(data.targets.map(({ id, details }) => {
    const source = readFileSync(new URL("../" + documentPath(details.path), import.meta.url), "utf8");
    const path = details.summaryAnchor
      ? documentPath(details.path) + "#" + details.summaryAnchor
      : details.path;
    const relevant = readSection(source, path)?.text;
    if (!relevant) throw new Error("Missing roadmap summary for " + id + " at " + path);
    const bullet = relevant.split(/\n(?=- )/).find(line => line.startsWith("- **" + id));
    const paragraph = bullet?.replace(/^- .*?\*\*.*?\*\*\s*/, "") || relevant.split(/\n\s*\n/).find(block => !/^(#|\||~~~|[-*] |[\x60]{3})/.test(block)) || relevant.split(/\n- /)[0].replace(/^- /, "");
    const plain = paragraph.replace(/\[([^\]]+)\]\([^)]+\)/g, "$1").replace(/\*\*/g, "").replace(/\x60/g, "")
      .replace(/\s+/g, " ").trim();
    const limit = 195;
    if (plain.length <= limit) return [id, plain];
    let excerpt = plain.slice(0, limit).replace(/\s+\S*$/, "");
    // Keep inline math intact for the same renderer used by the detail page.
    const start = excerpt.lastIndexOf("\\(");
    if (start > excerpt.lastIndexOf("\\)")) excerpt = excerpt.slice(0, start).trimEnd();
    return [id, excerpt + "…"];
  }));
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const data = JSON.parse(readFileSync(new URL("../docs-site/roadmap.json", import.meta.url), "utf8"));
  writeFileSync(new URL("../docs-site/roadmap-summaries.json", import.meta.url), JSON.stringify(summaries(data), null, 2) + "\n");
  writeFileSync(new URL("../docs-site/roadmap-references.json", import.meta.url), JSON.stringify(references(data), null, 2) + "\n");
  writeFileSync(new URL("../docs/roadmap.md", import.meta.url), markdown(data));
}
