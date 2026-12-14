import { loadSection } from "./roadmap-source.js";
const repository = "https://github.com/naoki-cpp/LeanCondensedMatter/";

export function filterTargets(targets, { area, track, status }) {
  return targets.filter(target =>
    (!area || target.areas.includes(area)) &&
    (!track || target.tracks.includes(track)) &&
    (!status || target.milestones.some(step => step.status === status)));
}

function element(tag, text = "") {
  const node = document.createElement(tag);
  node.textContent = text;
  return node;
}

function sourceLink({ path, label }) {
  const link = element("a", label + " ↗");
  link.href = repository + (path.endsWith("/") ? "tree/" : "blob/") + "main/" + path;
  return link;
}

function readingPanel(target) {
  const details = element("details");
  const summary = element("summary", "Research notes");
  const body = element("article");
  details.append(summary, body);
  details.addEventListener("toggle", async () => {
    if (!details.open || body.childElementCount) return;
    body.append(element("p", "Loading notes…"));
    try {
      const section = await loadSection(target.details.path);
      if (!section?.text) throw new Error("Section unavailable");
      body.replaceChildren(element("h3", section.heading));
      for (const [index, part] of section.text.split(/^```[^\n]*$/m).entries()) {
        if (index % 2) {
          body.append(element("pre", part.trim()));
          continue;
        }
        for (const block of part.trim().split(/\n\s*\n/)) {
          if (!block) continue;
          const heading = /^#+ /.test(block);
          const text = block.replace(/^#+ /, "").replace(/\[([^\]]+)\]\([^)]+\)/g, "$1")
            .replaceAll("`", "").replaceAll("**", "");
          body.append(element(heading ? "h4" : "p", text));
        }
      }
    } catch {
      body.replaceChildren(element("p", "Notes unavailable. Follow the source link below."));
    }
    body.append(sourceLink(target.details));
  });
  return details;
}

function selector(label, options) {
  const select = element("select");
  select.setAttribute("aria-label", label);
  for (const [value, text] of [["", label], ...options]) {
    const option = element("option", text);
    option.value = value;
    select.append(option);
  }
  return select;
}

export function renderRoadmap(section, { tracks, statuses, targets }) {
  const filters = element("div");
  filters.className = "roadmap-filters";
  const track = selector("All tracks", Object.entries(tracks).map(([key, item]) => [key, key + " · " + item.name]));
  const areas = [...new Set(targets.flatMap(target => target.areas))].sort();
  const area = selector("All areas", areas.map(key => [key, key.replace(/([a-z])([A-Z])/g, "$1 $2")]));
  const status = selector("All statuses", Object.keys(statuses).map(key => [key, key]));
  const count = element("span");
  count.setAttribute("role", "status");
  const search = element("input");
  search.type = "search";
  search.placeholder = "Search research targets…";
  search.setAttribute("aria-label", "Search research targets");
  filters.append(search, track, status, area, count);
  search.addEventListener("input", () => update());
  const description = element("p");
  const list = element("ul");
  const expand = element("button");
  expand.type = "button";
  const limit = 5;
  function update(expanded = false) {
    const query = (search.value ?? "").trim().toLowerCase();
    const matches = filterTargets(targets, { area: area.value, track: track.value, status: status.value }).filter(target =>
      [target.title, ...target.milestones.map(step => step.scope ?? "")].join(" ").toLowerCase().includes(query));
    count.textContent = matches.length + (matches.length === 1 ? " target" : " targets");
    description.textContent = [track.value && tracks[track.value].scope,
      status.value && statuses[status.value]].filter(Boolean).join(" · ");
    description.hidden = !description.textContent;
    list.replaceChildren();
    for (const target of matches.slice(0, expanded ? matches.length : limit)) {
      const row = element("li");
      const name = element("div");
      name.append(element("strong", target.title),
        element("small", target.tracks.map(key => tracks[key].name).join(" · ")));
      const progress = element("div");
      // Preserve all qualifications even when only one milestone matched the filter.
      for (const step of target.milestones) {
        const line = element("div");
        const badge = element("b", step.status);
        badge.className = "roadmap-" + step.status;
        line.append(badge);
        if (step.scope) line.append(element("span", step.scope));
        progress.append(line);
      }
      row.append(name, progress, sourceLink(target.details), readingPanel(target));
      list.append(row);
    }
    expand.hidden = matches.length <= limit;
    expand.setAttribute("aria-expanded", String(expanded));
    expand.textContent = expanded ? "Show fewer" : "Show all " + matches.length + " targets";
  }
  area.addEventListener("change", () => update());
  track.addEventListener("change", () => update());
  status.addEventListener("change", () => update());
  expand.addEventListener("click", () => update(expand.getAttribute("aria-expanded") !== "true"));
  section.replaceChildren(filters, description, list, expand);
  update();
}

export function roadmapSection() {
  const section = element("section");
  section.className = "roadmap-targets";
  section.append(element("p", "Loading research targets…"));
  fetch(new URL("./roadmap.json", import.meta.url), { cache: "no-cache" })
    .then(response => {
      if (!response.ok) throw new Error("Roadmap unavailable");
      return response.json();
    })
    .then(data => renderRoadmap(section, data))
    .catch(() => section.replaceChildren(sourceLink({ path: "docs/roadmap.md", label: "Read the roadmap on GitHub" })));
  return section;
}
