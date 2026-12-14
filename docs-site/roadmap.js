const repository = "https://github.com/naoki-cpp/LeanCondensedMatter/";
let request;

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

export function renderRoadmap(section, { tracks, statuses, targets }, area) {
  const filters = element("div");
  filters.className = "roadmap-filters";
  const track = selector("All tracks", Object.entries(tracks).map(([key, item]) => [key, key + " · " + item.name]));
  const status = selector("All statuses", Object.keys(statuses).map(key => [key, key]));
  const count = element("span");
  count.setAttribute("role", "status");
  filters.append(track, status, count);
  const description = element("p");
  const list = element("ul");
  const expand = element("button");
  expand.type = "button";
  const limit = 5;
  function update(expanded = false) {
    const matches = filterTargets(targets, { area, track: track.value, status: status.value });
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
      row.append(name, progress, sourceLink(target.details));
      list.append(row);
    }
    expand.hidden = matches.length <= limit;
    expand.setAttribute("aria-expanded", String(expanded));
    expand.textContent = expanded ? "Show fewer" : "Show all " + matches.length + " targets";
  }
  track.addEventListener("change", () => update());
  status.addEventListener("change", () => update());
  expand.addEventListener("click", () => update(expand.getAttribute("aria-expanded") !== "true"));
  section.replaceChildren(element("h3", area ? "Roadmap · " + area : "Roadmap"), filters, description, list, expand);
  update();
}

export function roadmapSection(path) {
  const section = element("section");
  section.className = "guide-roadmap";
  section.append(element("h3", "Roadmap"), element("p", "Loading research targets…"));
  request ??= fetch(new URL("./roadmap.json", import.meta.url), { cache: "no-cache" })
    .then(response => {
      if (!response.ok) throw new Error("Roadmap unavailable");
      return response.json();
    });
  request.then(data => {
    const area = path.split(".")[0];
    if (area && !data.targets.some(target => target.areas.includes(area))) section.hidden = true;
    else renderRoadmap(section, data, area);
  }).catch(() => {
    request = null;
    section.replaceChildren(sourceLink({ path: "docs/roadmap.md", label: "Read the roadmap on GitHub" }));
  });
  return section;
}
