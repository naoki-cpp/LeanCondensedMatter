import { loadRoadmap, resolveReferences } from "./roadmap-links.js";
import { catalogData } from "./catalog-data.js";
import { mathJaxReady } from "./lean-math.js";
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

function milestones(target) {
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
  return progress;
}

async function readNotes(body, target) {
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
  if (!await mathJaxReady || !body.isConnected) return;
  const original = body.cloneNode(true);
  try {
    await window.MathJax.typesetPromise([body]);
  } catch {
    window.MathJax.typesetClear?.([body]);
    body.replaceChildren(...original.childNodes);
  }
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

function areaIndex(targets, areas, selectArea) {
  const panel = element("div");
  panel.className = "area-index";
  const chart = element("div");
  chart.className = "area-chart";
  const reset = element("button", String(targets.length));
  reset.type = "button";
  reset.append(element("small", "All targets"));
  reset.addEventListener("click", () => selectArea(""));
  chart.append(reset);
  const fields = element("div");
  fields.append(element("h3", "Browse by field"));
  const colors = ["#337768", "#bc743f", "#557cb3", "#98658e", "#77a78a", "#cba14b"];
  const groups = areas.map(key => ({
    key, count: targets.filter(target => target.areas.includes(key)).length,
  })).sort((a, b) => b.count - a.count);
  const total = groups.reduce((sum, group) => sum + group.count, 0);
  const stops = [];
  let angle = 0;
  for (const [i, group] of groups.entries()) {
    const color = colors[i % colors.length];
    group.end = angle + group.count / total * 360;
    stops.push(color + " " + angle + "deg " + group.end + "deg");
    angle = group.end;
    const item = element("button", group.key.replace(/([a-z])([A-Z])/g, "$1 $2"));
    item.type = "button";
    item.style.borderLeftColor = color;
    item.append(element("strong", String(group.count)));
    item.addEventListener("click", () => selectArea(group.key));
    fields.append(item);
    group.button = item;
  }
  chart.style.background = "conic-gradient(" + stops.join(",") + ")";
  chart.addEventListener("click", event => {
    if (event.target !== chart) return;
    const box = chart.getBoundingClientRect();
    const x = event.clientX - box.left - box.width / 2;
    const y = event.clientY - box.top - box.height / 2;
    const degrees = (Math.atan2(x, -y) * 180 / Math.PI + 360) % 360;
    selectArea(groups.find(group => degrees < group.end).key);
  });
  fields.append(element("small", "A target can belong to several fields."));
  panel.append(chart, fields);
  panel.hidden = !groups.length;
  return { panel, mark(value) {
    for (const group of groups) group.button.setAttribute("aria-pressed", String(value === group.key));
  } };
}

export function renderRoadmap(section, { tracks, statuses, targets, references = {} }) {
  const filters = element("div");
  filters.className = "roadmap-filters";
  const track = selector("All tracks", Object.entries(tracks).map(([key, item]) => [key, key + " · " + item.name]));
  const initialTrack = new URLSearchParams(section.ownerDocument?.location?.search).get("track");
  if (initialTrack && Object.hasOwn(tracks, initialTrack)) track.value = initialTrack;
  const areas = [...new Set(targets.flatMap(target => target.areas))].sort();
  const area = selector("All areas", areas.map(key => [key, key.replace(/([a-z])([A-Z])/g, "$1 $2")]));
  const status = selector("All statuses", Object.keys(statuses).map(key => [key, key]));
  const count = element("span");
  count.setAttribute("role", "status");
  const search = element("input");
  search.type = "search";
  search.placeholder = "Search by ID, topic, module or declaration…";
  search.setAttribute("aria-label", "Search research targets");
  const order = selector("Target ID", [["title", "Title A–Z"], ["open", "Most open milestones"]]);
  order.setAttribute("aria-label", "Sort targets");
  order.addEventListener("change", () => update());
  const index = areaIndex(targets, areas, key => {
    area.value = key && area.value === key ? "" : key;
    update();
    search.focus({ preventScroll: true });
    filters.scrollIntoView?.({ block: "start" });
  });
  const progress = element("p");
  progress.className = "roadmap-progress";
  const steps = targets.flatMap(target => target.milestones);
  progress.textContent = steps.length + " milestones · " + Object.keys(statuses).map(key =>
    steps.filter(step => step.status === key).length + " " + (key === "idea" ? "ideas" : key)).join(" · ");
  filters.append(search, track, status, area, order, count);
  search.addEventListener("input", () => update());
  const description = element("p");
  const list = element("ul");
  const expand = element("button");
  expand.type = "button";
  const Observer = section.ownerDocument?.defaultView?.IntersectionObserver;
  const batchSize = 10;
  let observer;
  let matches;
  let shown;
  function update() {
    observer?.disconnect();
    observer = null;
    shown = 0;
    const query = (search.value ?? "").trim().toLowerCase();
    matches = filterTargets(targets, { area: area.value, track: track.value, status: status.value }).filter(target =>
      [target.id, target.title, target.details.label, target.details.path, ...target.areas,
        ...target.tracks.map(key => tracks[key].name), ...target.milestones.flatMap(step => [step.status, step.scope]),
        ...(references[target.id] ?? [])].join(" ").toLowerCase().includes(query));
    index.mark(area.value);
    if (order.value === "title") matches.sort((a, b) => a.title.localeCompare(b.title));
    if (order.value === "open") {
      const open = target => target.milestones.filter(step => step.status !== "proved").length;
      matches.sort((a, b) => open(b) - open(a));
    }
    count.textContent = matches.length + (matches.length === 1 ? " target" : " targets");
    description.textContent = [track.value && tracks[track.value].scope,
      status.value && statuses[status.value]].filter(Boolean).join(" · ");
    description.hidden = !description.textContent;
    list.replaceChildren();
    appendRows(5);
  }
  function appendRows(amount) {
    let last;
    for (const target of matches.slice(shown, shown + amount)) {
      const row = element("li");
      const name = element("div");
      const link = element("a", target.title);
      link.className = "target-link";
      link.href = "?view=roadmap&target=" + target.id;
      name.append(element("small", target.id), link,
        element("small", target.tracks.map(key => tracks[key].name).join(" · ")));
      row.append(name, milestones(target), element("span", "View details →"));
      list.append(row);
      last = row;
      shown++;
    }
    expand.hidden = Boolean(Observer) || shown >= matches.length;
    expand.textContent = "Show all " + matches.length + " targets";
    if (!Observer || shown >= matches.length) return;
    const current = new Observer(entries => {
      if (observer !== current || !entries.some(entry => entry.isIntersecting)) return;
      current.disconnect();
      observer = null;
      appendRows(batchSize);
    }, { rootMargin: "0px 0px 240px" });
    observer = current;
    current.observe(last);
  }
  area.addEventListener("change", () => update());
  track.addEventListener("change", () => {
    const view = section.ownerDocument?.defaultView;
    if (view) {
      const url = new URL(view.location.href);
      if (track.value) url.searchParams.set("track", track.value);
      else url.searchParams.delete("track");
      view.history.replaceState(view.history.state, "", url);
    }
    update();
  });
  status.addEventListener("change", () => update());
  expand.addEventListener("click", () => appendRows(matches.length));
  section.replaceChildren(index.panel, progress, filters, description, list, expand);
  update();
}

export function roadmapSection() {
  const section = element("section");
  section.className = "roadmap-targets";
  section.append(element("p", "Loading research targets…"));
  loadRoadmap().then(data => mountRoadmap(section, data))
    .catch(() => section.replaceChildren(sourceLink({ path: "docs/roadmap.md", label: "Read the roadmap on GitHub" })));
  return section;
}

let catalog;
function showReferences(container, tokens) {
  if (!tokens?.length) return;
  const summary = element("summary", "Explore references from these notes");
  container.append(summary);
  container.hidden = false;
  container.addEventListener("toggle", async () => {
    if (!container.open || container.childElementCount > 1) return;
    const content = element("div", "Finding declarations…");
    container.append(content);
    try {
      catalog ??= catalogData.search()
        .catch((error) => { catalog = undefined; throw error; });
      const { declarations, regions } = resolveReferences(await catalog, { notes: tokens }).byTarget.get("notes");
      if (!container.isConnected) return;
      content.replaceChildren();
      function link(text, params) {
        const anchor = element("a", text);
        anchor.href = "?" + new URLSearchParams(params);
        content.append(anchor);
      }
      if (regions.size) content.append(element("h4", "Modules"));
      for (const browse of regions) link(browse, { browse });
      if (declarations.size) content.append(element("h4", "Declarations"));
      for (const entry of declarations) link(entry.name, { browse: entry.module, declaration: entry.name });
      if (!content.childElementCount) content.textContent = "No matching references in the current catalog.";
    } catch {
      catalog = null;
      content.textContent = "Catalog unavailable. Close and reopen to retry.";
      container.addEventListener("toggle", () => content.remove(), { once: true });
    }
  });
}

function mountRoadmap(section, data) {
  const list = element("div");
  const detail = element("div");
  detail.className = "target-detail";
  const heading = section.parentElement.querySelector("h2");
  renderRoadmap(list, data);
  section.replaceChildren(list, detail);

  function route() {
    const id = new URLSearchParams(location.search).get("target");
    const target = data.targets.find(item => item.id === id);
    window.MathJax?.typesetClear?.([detail]);
    list.hidden = heading.hidden = Boolean(id);
    detail.hidden = !id;
    document.title = (target ? target.id + " · " : "") + "Roadmap · LeanCondensedMatter";
    if (!id) {
      const previous = history.state?.roadmap;
      if (previous) {
        list.querySelector(`a[href$="target=${previous.id}"]`)?.focus({ preventScroll: true });
        window.scrollTo(0, previous.y);
      }
      return;
    }
    const back = element("a", "← Roadmap");
    back.href = "?view=roadmap";
    if (history.state?.fromRoadmap) back.addEventListener("click", event => {
      if (modified(event)) return;
      event.preventDefault();
      history.back();
    });
    const title = element("h2", target?.title ?? "Target not found");
    title.tabIndex = -1;
    detail.replaceChildren(back, title);
    if (target) {
      const notes = element("article");
      detail.append(element("small", [id, ...target.tracks.map(key => data.tracks[key].name)].join(" · ")),
        milestones(target), notes);
      const links = element("details");
      links.className = "roadmap-references";
      links.hidden = true;
      detail.insertBefore(links, notes);
      showReferences(links, data.references[target.id]);
      readNotes(notes, target);
    }
    title.focus({ preventScroll: true });
    window.scrollTo(0, 0);
  }

  function modified(event) {
    return event.ctrlKey || event.metaKey || event.shiftKey || event.altKey || event.button !== 0;
  }
  list.addEventListener("click", event => {
    const link = event.target.closest(".target-link");
    if (!link || modified(event)) return;
    event.preventDefault();
    const id = new URL(link.href).searchParams.get("target");
    history.replaceState({ roadmap: { id, y: window.scrollY } }, "", location.href);
    history.pushState({ fromRoadmap: true }, "", link.href);
    route();
  });
  window.addEventListener("popstate", route);
  route();
}
