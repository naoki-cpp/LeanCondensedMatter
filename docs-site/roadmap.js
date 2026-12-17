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

function progressOf(targets) {
  const steps = targets.flatMap(target => target.milestones);
  const proved = steps.filter(step => step.status === "proved").length;
  const percent = steps.length ? Math.round(100 * proved / steps.length) : 0;
  return { steps, proved, percent };
}

function svg(tag, attributes) {
  const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value);
  return node;
}

const ring = { center: 150, hole: 63, fieldEdge: 111, targetStart: 114, edge: 148 };
const pageSize = { initial: 5, next: 10 };

function fieldColor(key) {
  let hash = 0;
  for (const char of key) hash = (Math.imul(hash, 127) + char.codePointAt(0)) >>> 0;
  return "hsl(" + hash % 360 + " 45% 33%)";
}

function sector(start, end, inner, outer) {
  const xy = (r, angle) => [ring.center + r * Math.sin(angle), ring.center - r * Math.cos(angle)].join(",");
  const arc = (r, sweep) => " A " + r + " " + r + " 0 " + Number(end - start > Math.PI) + " " + sweep + " ";
  // An SVG arc cannot end at its own starting point.
  end = Math.min(end, start + 2 * Math.PI - .0001);
  return svg("path", { d: "M" + xy(outer, start) + arc(outer, 1) + xy(outer, end) +
    " L" + xy(inner, end) + arc(inner, 0) + xy(inner, start) + "Z" });
}

function fieldLabel(label, angle, span) {
  const radius = (ring.hole + ring.fieldEdge) / 2;
  const depth = ring.fieldEdge - ring.hole;
  const arc = radius * span;
  const radial = arc < depth;
  const x = ring.center + radius * Math.sin(angle);
  const y = ring.center - radius * Math.cos(angle);
  // Keep the lettering upright on both halves of the ring.
  const rotation = (angle * 180 / Math.PI + (radial ? 0 : 90)) % 180 - 90;
  const text = svg("text", { class: "field-label", "text-anchor": "middle",
    transform: "translate(" + x + " " + y + ") rotate(" + rotation + ")",
    "aria-hidden": "true" });
  const words = label.split(" ");
  for (const [i, word] of words.entries()) {
    const line = svg("tspan", { x: 0, y: 4 + (i - (words.length - 1) / 2) * 14 });
    line.textContent = word;
    text.append(line);
  }
  const width = Math.max(arc, depth) - 5;
  const height = Math.min(arc, depth) - 4;
  document.fonts?.ready.then(() => {
    if (!text.isConnected) return;
    const box = text.getBBox();
    const scale = Math.min(1, width / box.width, height / box.height);
    if (scale < .65) text.setAttribute("visibility", "hidden");
    else if (scale < 1) text.setAttribute("transform", text.getAttribute("transform") + " scale(" + scale + ")");
  });
  return text;
}

function areaIndex(targets, areas, selectArea) {
  const panel = element("div");
  panel.className = "area-index";
  const chart = element("div");
  chart.className = "area-chart";
  const rings = svg("svg", { viewBox: [0, 0, ring.center * 2, ring.center * 2].join(" "), "aria-label": "Fields and research targets" });
  const reset = element("button", String(targets.length));
  reset.type = "button";
  reset.append(element("small", "All targets"));
  reset.addEventListener("click", () => selectArea(""));
  chart.append(rings, reset);
  const fields = element("div");
  fields.append(element("h3", "Browse by field"));
  const preview = element("div");
  preview.className = "ring-preview";
  preview.hidden = true;
  const go = element("a");
  go.className = "preview-target";
  const close = element("button", "×");
  close.type = "button";
  close.setAttribute("aria-label", "Close preview");
  const caption = element("span");
  preview.append(caption, go, close);
  const diagram = element("div");
  diagram.className = "field-diagram";
  diagram.append(chart, preview);
  let selected;
  function hidePreview() {
    selected?.setAttribute("aria-current", "false");
    selected = null;
    preview.hidden = true;
  }
  close.addEventListener("click", hidePreview);
  function showPreview(link, name, interactive = false) {
    hidePreview();
    selected = link;
    link.setAttribute("aria-current", "true");
    caption.hidden = interactive;
    caption.textContent = name;
    go.hidden = close.hidden = !interactive;
    go.textContent = name + " →";
    go.href = link.getAttribute("href");
    preview.hidden = false;
  }
  const groups = areas.map(key => ({
    key, entries: targets.filter(target => target.areas.includes(key)),
  })).sort((a, b) => b.entries.length - a.entries.length);
  const total = groups.reduce((sum, group) => sum + group.entries.length, 0);
  const unit = total ? 2 * Math.PI / total : 0;
  let offset = 0;
  for (const group of groups) {
    const color = fieldColor(group.key);
    const label = group.key.replace(/([a-z])([A-Z])/g, "$1 $2");
    const segment = svg("g", { fill: color });
    const inner = sector(offset * unit, (offset + group.entries.length) * unit, ring.hole, ring.fieldEdge);
    const title = svg("title", {});
    title.textContent = label + " · " + group.entries.length + " targets";
    inner.append(title);
    inner.addEventListener("click", () => selectArea(group.key));
    const span = group.entries.length * unit;
    segment.append(inner, fieldLabel(label, offset * unit + span / 2, span));
    for (const target of group.entries) {
      const name = target.id + " · " + target.title;
      const link = svg("a", { href: "?view=roadmap&target=" + target.id, class: "ring-target",
        "aria-label": name, tabindex: "-1" });
      const tip = svg("title", {});
      tip.textContent = name;
      link.append(tip, sector(offset * unit, ++offset * unit, ring.targetStart, ring.edge));
      let touch = false;
      link.addEventListener("pointerdown", event => { touch = event.pointerType === "touch"; });
      link.addEventListener("pointerenter", event => {
        if (event.pointerType === "mouse") showPreview(link, name);
      });
      link.addEventListener("pointerleave", event => {
        if (event.pointerType === "mouse" && selected === link && go.hidden) hidePreview();
      });
      link.addEventListener("click", event => {
        if (!touch && event.pointerType !== "touch") return;
        event.preventDefault();
        showPreview(link, name, true);
      });
      segment.append(link);
    }
    rings.append(segment);
    const item = element("button", label);
    item.type = "button";
    item.style.borderLeftColor = color;
    item.append(element("strong", String(group.entries.length)));
    const { proved, steps } = progressOf(group.entries);
    item.append(element("small", proved + "/" + steps.length + " milestones proved"));
    item.addEventListener("click", () => selectArea(group.key));
    fields.append(item);
    group.button = item;
    group.segment = segment;
  }
  fields.append(element("small", "Select a field inside the ring. Hover or tap the outer ring to preview a target. Targets appear in every field they belong to."));
  panel.append(diagram, fields);
  panel.hidden = !groups.length;
  return { panel, fields, mark(value) {
    hidePreview();
    for (const group of groups) {
      group.button.setAttribute("aria-pressed", String(value === group.key));
      group.segment.setAttribute("class", value && value !== group.key ? "field-muted" : "");
    }
  } };
}

export function renderRoadmap(section, { tracks, statuses, targets, references = {}, summaries = {} }) {
  const filters = element("div");
  filters.className = "roadmap-filters";
  const track = selector("All tracks", Object.entries(tracks).map(([key, item]) => [key, key + " · " + item.name]));
  const params = new URLSearchParams(section.ownerDocument?.location?.search);
  const initialTrack = params.get("track");
  if (initialTrack && Object.hasOwn(tracks, initialTrack)) track.value = initialTrack;
  const areas = [...new Set(targets.flatMap(target => target.areas))].sort();
  const area = selector("All areas", areas.map(key => [key, key.replace(/([a-z])([A-Z])/g, "$1 $2")]));
  if (areas.includes(params.get("area"))) area.value = params.get("area");
  let status = Object.hasOwn(statuses, params.get("status")) ? params.get("status") : "";
  const count = element("span");
  count.setAttribute("role", "status");
  const search = element("input");
  search.type = "search";
  search.value = params.get("q") ?? "";
  search.placeholder = "Search research targets…";
  search.setAttribute("aria-label", "Search research targets");
  const order = selector("Target ID", [["title", "Title A–Z"], ["open", "Most open milestones"]]);
  if (params.has("order")) order.value = params.get("order");
  order.setAttribute("aria-label", "Sort targets");
  order.addEventListener("change", () => update());
  const heading = element("h3", "Research targets");
  heading.tabIndex = -1;
  heading.append(count);
  const more = element("details");
  more.append(element("summary", "Filters & order"), track, area, order);
  const chips = element("div");
  chips.className = "roadmap-chips";
  const states = element("div");
  states.className = "roadmap-states";
  const buttons = new Map();
  for (const key of ["", ...Object.keys(statuses)]) {
    const button = element("button", key ? key[0].toUpperCase() + key.slice(1) : "All");
    button.type = "button";
    button.addEventListener("click", () => { status = key; update(); });
    buttons.set(key, button);
    states.append(button);
  }
  function reset() {
    track.value = area.value = order.value = search.value = status = "";
    more.open = false;
  }
  const index = areaIndex(targets, areas, key => {
    if (!key) reset();
    else area.value = area.value === key ? "" : key;
    update();
  });
  const results = element("button");
  results.type = "button";
  results.className = "show-targets";
  results.addEventListener("click", () => {
    heading.focus({ preventScroll: true });
    heading.scrollIntoView?.({ block: "start" });
  });
  index.fields.append(results);
  const progress = element("div");
  progress.className = "roadmap-progress";
  const { steps, proved, percent } = progressOf(targets);
  const bar = element("progress");
  bar.max = steps.length || 1;
  bar.value = proved;
  bar.setAttribute("aria-label", "Proved milestones across all targets");
  progress.append(element("strong", proved + " of " + steps.length + " milestones proved (" + percent + "%)"),
    bar, element("small", Object.keys(statuses).map(key =>
      steps.filter(step => step.status === key).length + " " + (key === "idea" ? "ideas" : key)).join(" · ")));
  progress.append(element("small", "A target is a research question. Its milestones are individual proof goals. Tracks group targets by research plan, fields by subject. A target can belong to multiple groups and counts once in the overall totals."));
  const loaded = element("p");
  loaded.className = "roadmap-loaded";
  filters.append(search, states, more, chips);
  search.addEventListener("input", () => update());
  const description = element("p");
  const list = element("ul");
  const expand = element("button");
  expand.type = "button";
  const Observer = section.ownerDocument?.defaultView?.IntersectionObserver;

  let observer;
  let matches;
  let shown;
  function update() {
    observer?.disconnect();
    observer = null;
    shown = 0;
    const query = (search.value ?? "").trim().toLowerCase();
    matches = filterTargets(targets, { area: area.value, track: track.value, status }).filter(target =>
      [target.id, target.title, summaries[target.id], target.details.label, target.details.path, ...target.areas,
        ...target.tracks.map(key => tracks[key].name), ...target.milestones.flatMap(step => [step.status, step.scope]),
        ...(references[target.id] ?? [])].join(" ").toLowerCase().includes(query));
    syncFilters();
    index.mark(area.value);
    for (const [key, button] of buttons) button.setAttribute("aria-pressed", String(status === key));
    chips.replaceChildren();
    for (const [label, clear] of [
      [area.value?.replace(/([a-z])([A-Z])/g, "$1 $2"), () => { area.value = ""; }],
      [tracks[track.value]?.name, () => { track.value = ""; }],
      [status, () => { status = ""; }],
      [query, () => { search.value = ""; }],
    ]) {
      if (!label) continue;
      const remove = element("button", label + " ×");
      remove.type = "button";
      remove.setAttribute("aria-label", "Remove " + label);
      remove.addEventListener("click", () => { clear(); update(); heading.focus({ preventScroll: true }); });
      chips.append(remove);
    }
    chips.hidden = !(query || area.value || track.value || status);
    if (order.value === "title") matches.sort((a, b) => a.title.localeCompare(b.title));
    if (order.value === "open") {
      const open = target => target.milestones.filter(step => step.status !== "proved").length;
      matches.sort((a, b) => open(b) - open(a));
    }
    count.textContent = matches.length + (matches.length === 1 ? " target" : " targets");
    results.textContent = "View " + count.textContent + " ↓";
    description.textContent = [track.value && tracks[track.value].scope,
      status && statuses[status]].filter(Boolean).join(" · ");
    description.hidden = !description.textContent;
    globalThis.window?.MathJax?.typesetClear?.([list]);
    list.replaceChildren();
    appendRows(pageSize.initial);
  }
  function appendRows(amount) {
    let last;
    const formulas = [];
    for (const target of matches.slice(shown, shown + amount)) {
      const row = element("li");
      const name = element("div");
      const link = element("a", target.title);
      link.className = "target-link";
      link.href = "?view=roadmap&target=" + target.id;
      name.append(element("small", target.id), link,
        element("small", target.tracks.map(key => tracks[key].name).join(" · ")));
      const excerpt = summaries[target.id];
      if (excerpt) {
        const paragraph = element("p", excerpt);
        name.append(paragraph);
        if (excerpt.includes("\\(")) formulas.push(paragraph);
      }
      row.append(name, milestones(target), element("span", "View details →"));
      list.append(row);
      last = row;
      shown++;
    }
    if (formulas.length) mathJaxReady.then(async ready => {
      if (!ready || !formulas[0].isConnected) return;
      try {
        await window.MathJax.typesetPromise(formulas);
      } catch {
        window.MathJax.typesetClear?.(formulas);
      }
    });
    loaded.textContent = matches.length ? shown + " of " + matches.length + " targets" : "No matches. Try removing a filter.";
    expand.hidden = Boolean(Observer) || shown >= matches.length;
    expand.textContent = "Show all " + matches.length + " targets";
    if (!Observer || shown >= matches.length) return;
    const current = new Observer(entries => {
      if (observer !== current || !entries.some(entry => entry.isIntersecting)) return;
      current.disconnect();
      observer = null;
      appendRows(pageSize.next);
    }, { rootMargin: "0px 0px 240px" });
    observer = current;
    current.observe(last);
  }
  area.addEventListener("change", () => update());
  function syncFilters() {
    const view = section.ownerDocument?.defaultView;
    if (!view?.location) return;
    const url = new URL(view.location.href);
    if (url.searchParams.has("target")) return;
    for (const [key, value] of Object.entries({
      track: track.value, area: area.value, status, order: order.value, q: search.value.trim(),
    })) {
      if (value) url.searchParams.set(key, value);
      else url.searchParams.delete(key);
    }
    if (url.href !== view.location.href) view.history.replaceState(view.history.state, "", url);
  }
  track.addEventListener("change", () => update());
  expand.addEventListener("click", () => appendRows(matches.length));
  section.replaceChildren(progress, index.panel, heading, filters, description, list, expand, loaded);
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

  let origin;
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
        const source = origin?.isConnected ? origin : list.querySelector(`.target-link[href$="target=${previous.id}"]`);
        source?.focus({ preventScroll: true });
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
    const link = event.target.closest(".target-link, .ring-target, .preview-target");
    if (event.defaultPrevented || !link || modified(event)) return;
    origin = link;
    event.preventDefault();
    const url = new URL(link.getAttribute("href"), location.href);
    const id = url.searchParams.get("target");
    history.replaceState({ roadmap: { id, y: window.scrollY } }, "", location.href);
    history.pushState({ fromRoadmap: true }, "", url);
    route();
  });
  window.addEventListener("popstate", route);
  route();
}
