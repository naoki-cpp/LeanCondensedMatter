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
  return Object.fromEntries(data.targets.map(({ id, details, milestones }) => {
    const source = readFileSync(new URL("../" + documentPath(details.path), import.meta.url), "utf8");
    const text = readSection(source, details.path)?.text ?? "";
    const section = milestones[0]?.scope?.match(/^SW\d+/)?.[0];
    const bullet = text.split(/\n(?=- )/).find(line => line.startsWith("- **" + id));
    const relevant = section && text.includes("### " + section + ":")
      ? text.slice(text.indexOf("### " + section + ":")) : text;
    const paragraph = bullet?.replace(/^- .*?\*\*.*?\*\*\s*/, "") || relevant.split(/\n\s*\n/).find(block => !/^(#|\||~~~|[-*] |[\x60]{3})/.test(block)) || relevant.split(/\n- /)[0].replace(/^- /, "");
    const plain = paragraph.replace(/\[([^\]]+)\]\([^)]+\)/g, "$1").replace(/\*\*/g, "").replace(/\x60/g, "")
      .replace(/\\[()]/g, "").replace(/\\(ge|ne|hbar|mu|beta)(?![A-Za-z])/g,
        (_, symbol) => ({ ge: "≥", ne: "≠", hbar: "ℏ", mu: "μ", beta: "β" })[symbol])
      .replace(/\s+/g, " ").trim();
    return [id, plain.length > 195 ? plain.slice(0, 195).replace(/\s+\S*$/, "") + "…" : plain];
  }));
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const data = JSON.parse(readFileSync(new URL("../docs-site/roadmap.json", import.meta.url), "utf8"));
  writeFileSync(new URL("../docs-site/roadmap-summaries.json", import.meta.url), JSON.stringify(summaries(data), null, 2) + "\n");
  writeFileSync(new URL("../docs-site/roadmap-references.json", import.meta.url), JSON.stringify(references(data), null, 2) + "\n");
  writeFileSync(new URL("../docs/roadmap.md", import.meta.url), markdown(data));
}
