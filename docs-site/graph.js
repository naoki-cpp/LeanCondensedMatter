import { bindPinchZoom } from "./pinch-zoom.js";
import { searchCatalog } from "./catalog-search.js";
import { buildGraphScene, loadGraphNeighborhood } from "./graph-layout.js";
import { catalogData } from "./catalog-data.js";
import { createGraphPresentation } from "./graph-presentation.js";
import { readExplorerLocation, writeExplorerLocation } from "./explorer-location.js";
import { createExplorerComposition } from "./explorer-composition.js";
import { addMapSearchSlot, createMapHeader } from "./map-header.js";
import { cameraProgress, canAnimateCamera, createCameraFrames, zoomFactorForKey, zoomFactorForWheel } from "./map-zoom.js";
import { createModuleOverview } from "./module-overview.js";
import { createDeclarationVisibility } from "./declaration-visibility.js";
import { declarationAllowed } from "./declaration-model.js";
import { renderModuleSummary } from "./module-summary.js";
import { curvedEdgePath } from "./graph-edge.js";
import { buildModuleGraphCatalog } from "./module-import-map.js";
import { declarationRelations, declarationSourceLink, declarationStatement } from "./declaration-details.js";
import {
  graphNodeLabelAttributes,
  graphLabelLines,
  graphNodeRadius,
} from "./graph-style.js";

const SVG_NS = "http://www.w3.org/2000/svg";
const SEARCH_LIMIT = 10;
const MODULES_URL = "https://raw.githubusercontent.com/naoki-cpp/LeanCondensedMatter/graph-data/module-imports.json";
const graphCamera = createCameraFrames();

const state = {
  catalog: [],
  byName: new Map(),
  theoremCatalog: [],
  theoremByName: new Map(),
  moduleCatalog: [],
  moduleByName: new Map(),
  graphKind: "theorems",
  root: null,
  selected: null,
  browse: null,
  mapSelection: null,
  returnBrowse: null,
  returnMap: null,
  page: "overview",
  direction: "both",
  depth: 2,
  module: "*",
  highlights: new Set(),
  kind: "*",
  generated: false,
  searchResults: [],
  searchIndex: -1,
  graphBounds: null,
  viewBox: null,
  drag: null,
};

const graphToolbar = document.querySelector(".graph-toolbar");
const ui = {
  overviewLink: document.querySelector("#overview-link"),
  moduleImportsLink: document.querySelector("#module-imports-link"),
  tabs: document.querySelector(".explorer-tabs"),
  declarationsPanel: document.querySelector("#declarations-panel"),
  importsPanel: document.querySelector("#imports-panel"),
  appShell: document.querySelector(".app-shell"),
  searchForm: document.querySelector("#search-form"),
  controls: document.querySelector(".graph-controls"),
  controlsHome: document.querySelector("#graph-controls-home"),
  backToMap: document.querySelector("#back-to-map"),
  kindFilter: document.querySelector("#kind-filter"),
  generatedFilter: document.querySelector("#generated-filter"),
  searchLabel: document.querySelector("#search-form > label"),
  search: document.querySelector("#theorem-search"),
  searchResults: document.querySelector("#search-results"),
  searchStatus: document.querySelector("#search-status"),
  direction: document.querySelector("#direction"),
  depth: document.querySelector("#depth"),
  module: document.querySelector("#module-filter"),
  moduleFilterLabel: document.querySelector("#module-filter").closest("label"),
  wrapperHighlightLabel: document.querySelector('[data-highlight="wrapper"]').closest("label"),
  graphLegend: document.querySelector(".legend"),
  graphMapHeader: createMapHeader("", document.querySelector("#graph-map-header")),
  graphMapControls: document.querySelector("#graph-map-controls"),
  graph: document.querySelector("#graph"),
  viewport: document.querySelector("#graph-viewport"),
  overview: document.querySelector("#overview"),
  graphToolbar,
  graphMapSearch: addMapSearchSlot(graphToolbar),
  graphStatus: document.querySelector("#graph-status"),
  detail: document.querySelector("#detail"),
  highlightInputs: [...document.querySelectorAll("[data-highlight]")],
};

const composition = createExplorerComposition(ui);
let moduleOverview = null;
let moduleSummary = null;
let moduleSummaryError;
const regionRequests = new Map();
const regionRows = new Map();
let graphDirectory;
let directoryRequest;
let graphRevision = 0;
let graphNeighborhoodCache;
let declarationRequest;
let locationRevision = 0;
let searchRevision = 0;
let visibility;
let visibilityKey;

function visibleDeclarations() {
  const key = `${state.kind}:${state.generated}`;
  if (visibilityKey !== key) {
    visibility = createDeclarationVisibility(state.theoremCatalog, state.kind, state.generated);
    visibilityKey = key;
  }
  return visibility;
}

function svg(tag, attributes = {}) {
  const node = document.createElementNS(SVG_NS, tag);
  for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, String(value));
  return node;
}

function element(tag, className = "", text = "") {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text) node.textContent = text;
  return node;
}

function shortModule(moduleName) {
  const prefix = "LeanCondensedMatter.";
  return moduleName.startsWith(prefix) ? moduleName.slice(prefix.length) : moduleName;
}

function declarationBaseName(name) {
  return name.split(".").at(-1) ?? name;
}

function displayName(name) {
  const parts = name.split(".");
  if (!state.root) return parts.length <= 3 ? name : `…${parts.slice(-3).join(".")}`;
  const rootParts = state.root.split(".");
  let common = 0;
  while (common < parts.length && common < rootParts.length && parts[common] === rootParts[common]) common += 1;
  const contextual = parts.slice(common).join(".");
  if (contextual && contextual.length <= 52) return contextual;
  const base = declarationBaseName(name);
  return base;
}

function moduleAllowed(name) {
  if (state.graphKind === "modules") return true;
  const entry = (moduleOverview ? state.theoremByName : graphDirectory ?? state.theoremByName).get(name);
  return declarationAllowed(entry, state.kind, state.generated) &&
    (state.module === "*" || entry.module === state.module);
}

function highlightMatches(entry) {
  const highlights = state.graphKind === "modules"
    ? new Set([...state.highlights].filter((name) => name !== "wrapper"))
    : state.highlights;
  if (highlights.size === 0) return null;
  return (
    (highlights.has("terminal") && entry.terminal) ||
    (highlights.has("zero") && entry.compiledConsumerCount === 0) ||
    (highlights.has("single") && entry.singleCompiledConsumer) ||
    (highlights.has("wrapper") && entry.directWrapperOf != null)
  );
}

function isTreeEdge(source, target, levels, parents) {
  const sourceLevel = levels.get(source);
  const targetLevel = levels.get(target);
  if (targetLevel < 0) return parents.get(target) === source;
  if (sourceLevel > 0) return parents.get(source) === target;
  return false;
}

function edgeBranch(source, target, levels, branchFor) {
  const targetLevel = levels.get(target);
  return targetLevel < 0 ? branchFor.get(target) : branchFor.get(source);
}

function setBranchFocus(branch) {
  for (const item of ui.graph.querySelectorAll("[data-branch]")) {
    const ownBranch = item.getAttribute("data-branch");
    const baseOpacity = Number(item.getAttribute("data-base-opacity") ?? "1");
    item.style.opacity = !branch || ownBranch === branch || ownBranch === "root"
      ? String(baseOpacity)
      : "0.22";
    if (item.dataset.crossLink === "true") {
      item.setAttribute("stroke-opacity", branch && ownBranch === branch ? item.dataset.focusedOpacity : item.dataset.restingOpacity);
    }
  }
}

function setGraphViewBox(viewBox) {
  const rect = ui.graph.getBoundingClientRect();
  const labelScale = rect.width && rect.height
    ? Math.max(1, Math.max(viewBox.width / rect.width, viewBox.height / rect.height))
    : 1;
  state.viewBox = viewBox;
  ui.graph.setAttribute("viewBox", `${viewBox.x} ${viewBox.y} ${viewBox.width} ${viewBox.height}`);
  for (const label of ui.graph.querySelectorAll(".graph-label")) {
    label.setAttribute("transform", `translate(${label.dataset.x}, ${label.dataset.y}) scale(${labelScale})`);
  }
  const labelLayoutKey = [viewBox.x, viewBox.y, viewBox.width, viewBox.height, rect.width, rect.height].join(":");
  if (state.labelLayoutKey !== labelLayoutKey) {
    state.labelLayoutKey = labelLayoutKey;
    declutterGraphLabels(rect);
  }
}

function declutterGraphLabels(viewport) {
  const labels = [...ui.graph.querySelectorAll(".graph-label:not(.graph-label-secondary)")];
  // Batch visibility writes, then all measurements, then the resulting visibility writes.
  labels.forEach((label) => label.classList.remove("graph-label-collapsed"));
  const measured = labels.map((label) => ({ label, bounds: label.getBoundingClientRect(), priority: Number(label.dataset.priority) }))
    .sort((a, b) => a.priority - b.priority);
  const accepted = [];
  const collapsed = [];
  for (const item of measured) {
    const box = item.bounds;
    const clipped = box.left < viewport.left + 6 || box.right > viewport.right - 6 ||
      box.top < viewport.top + 6 || box.bottom > viewport.bottom - 6;
    const overlap = accepted.some(({ bounds }) => box.left < bounds.right + 5 && box.right + 5 > bounds.left &&
      box.top < bounds.bottom + 5 && box.bottom + 5 > bounds.top);
    if (item.priority > 1 && (clipped || overlap)) collapsed.push(item.label);
    else accepted.push(item);
  }
  collapsed.forEach((label) => label.classList.add("graph-label-collapsed"));
}

function fitGraph() {
  if (!state.graphBounds) return;
  // Include labels in the fitted area; a second pass accounts for their minimum display scale.
  for (let pass = 0; pass < 2; pass += 1) {
    const content = ui.graph.getBBox();
    if (content.width > 0 && content.height > 0) {
      const padding = 36;
      state.graphBounds = { x: content.x - padding, y: content.y - padding,
        width: content.width + padding * 2, height: content.height + padding * 2 };
    }
    setGraphViewBox({ ...state.graphBounds });
  }
}

function stopGraphCamera() {
  graphCamera.stop();
}

function resetGraphCamera() {
  if (graphCamera.running || !state.graphBounds || !state.viewBox) return;
  const start = state.viewBox;
  const target = state.graphBounds;
  const keys = ["x", "y", "width", "height"];
  if (keys.every((key) => start[key] === target[key])) return;
  if (!canAnimateCamera()) {
    setGraphViewBox({ ...target });
    return;
  }
  let startedAt;
  function step(now) {
    startedAt ??= now;
    const progress = cameraProgress(now - startedAt);
    setGraphViewBox(progress === 1 ? { ...target } : Object.fromEntries(keys.map((key) =>
      [key, start[key] + (target[key] - start[key]) * progress])));
    return progress < 1;
  }
  graphCamera.start(step);
}

function zoomGraph(factor, clientX = null, clientY = null) {
  if (!state.viewBox || !state.graphBounds) return;
  stopGraphCamera();
  const transform = clientX === null ? null : ui.graph.getScreenCTM();
  const point = transform ? new DOMPoint(clientX, clientY).matrixTransform(transform.inverse()) : null;
  const px = point ? (point.x - state.viewBox.x) / state.viewBox.width : 0.5;
  const py = point ? (point.y - state.viewBox.y) / state.viewBox.height : 0.5;
  const anchorX = state.viewBox.x + state.viewBox.width * px;
  const anchorY = state.viewBox.y + state.viewBox.height * py;
  const minWidth = Math.min(220, state.graphBounds.width);
  const maxWidth = state.graphBounds.width * 3;
  const width = Math.min(maxWidth, Math.max(minWidth, state.viewBox.width / factor));
  if (width === state.viewBox.width) return;
  const aspect = state.viewBox.height / state.viewBox.width;
  const height = width * aspect;
  setGraphViewBox({
    x: anchorX - width * px,
    y: anchorY - height * py,
    width,
    height,
  });
}

function appendNodeLabel(nodes, name, position, root, selected, showLeafLabel) {
  const depth = Math.abs(position.level);
  const offset = root ? 32 : depth === 1 ? 22 : 16;
  const labelPoint = root
    ? { x: 0, y: offset }
    : { x: Math.cos(position.angle) * offset, y: Math.sin(position.angle) * offset };
  const cosine = Math.cos(position.angle);
  const anchor = root || Math.abs(cosine) < 0.2 ? "middle" : cosine > 0 ? "start" : "end";
  const visible = root || selected || depth === 1 || showLeafLabel;
  const label = svg("g", { class: `graph-label${visible ? "" : " graph-label-secondary"}`, "aria-hidden": "true",
    "data-priority": root ? 0 : selected ? 1 : depth === 1 ? 2 : 3,
    "data-x": labelPoint.x, "data-y": labelPoint.y,
    transform: `translate(${labelPoint.x}, ${labelPoint.y})` });
  const lines = graphLabelLines(displayName(name));
  const text = svg("text", {
    class: "node-label",
    x: 0,
    y: 0,
    "text-anchor": anchor,
    ...graphNodeLabelAttributes({ depth, root, selected }),
  });
  lines.forEach((line, index) => {
    const span = svg("tspan", { x: 0, y: index * (root ? 19 : 17) });
    span.textContent = line;
    text.append(span);
  });
  label.append(text);
  nodes.append(label);
}

const compactSearch = window.matchMedia("(max-width: 760px)");
function updateSearchHint() {
  ui.search.placeholder = compactSearch.matches ? "Search…"
    : state.graphKind === "modules" ? "Module name…" : "Declaration, module, or documentation…";
}
compactSearch.addEventListener("change", updateSearchHint);

function setGraphModeChrome(focusTarget) {
  const modules = state.graphKind === "modules";
  const overview = state.page === "overview";
  const title = overview ? null : modules ? shortModule(state.root) : `Dependency graph for ${state.root}`;
  composition.show(state.page, title, focusTarget);
  ui.kindFilter.closest("label").hidden = modules;
  ui.generatedFilter.closest("label").hidden = modules;
  ui.searchLabel.textContent = modules ? "Module" : "Declaration";
  updateSearchHint();
  ui.direction.closest(".control-grid").hidden = overview;
  ui.moduleFilterLabel.hidden = modules || overview;
  ui.highlightInputs[0].closest(".highlight-controls").hidden = overview;
  ui.graphLegend.hidden = overview;
  ui.wrapperHighlightLabel.hidden = modules;
  ui.graph.setAttribute("aria-label", modules
    ? "Interactive Lean module import graph"
    : "Interactive declaration dependency graph");
  const [terminal, zero, single] = ui.highlightInputs;
  terminal.nextSibling.nodeValue = modules ? " no project imports" : " terminal";
  zero.nextSibling.nodeValue = modules ? " no importers" : " zero consumer";
  single.nextSibling.nodeValue = modules ? " one importer" : " single consumer";
  ui.graphLegend.replaceChildren(...createGraphPresentation(state.graphKind).legend().map((item) => {
    const row = element("span");
    const icon = svg("svg", { width: 22, height: 14, viewBox: "0 0 22 14", "aria-hidden": "true" });
    icon.append(svg(item.shape === "node" ? "circle" : "path", {
      ...(item.shape === "node" ? { cx: 7, cy: 7, r: 4.5 } : { d: "M 1 7 L 16 7", fill: "none" }),
      ...item.attributes,
      ...(item.shape === "edge" ? { "stroke-opacity": 0.85, "marker-end": "none" } : {}),
    }));
    if (item.shape === "edge") icon.append(svg("path", { d: "M 15 4 L 21 7 L 15 10 Z", fill: item.attributes.stroke }));
    row.append(icon, document.createTextNode(item.label));
    return row;
  }));
}

function renderGraph({ preserveView = false } = {}) {
  const revision = ++graphRevision;
  ui.detail.querySelector(".graph-load-retry")?.remove();
  if (state.graphKind === "modules" || moduleOverview || !graphDirectory) {
    if (state.graphKind === "theorems" && moduleOverview) state.byName = state.theoremByName;
    drawGraph({ preserveView });
    return;
  }
  const { root, direction, depth, kind, generated, module } = state;
  if (!root) return;
  const key = JSON.stringify([root, direction, depth, kind, generated, module]);
  const show = (result) => {
    if (revision !== graphRevision || state.page !== "theorem" || state.root !== root) return;
    graphNeighborhoodCache = { key, result };
    state.byName = result.rows;
    drawGraph({ preserveView, neighborhood: result.neighborhood });
  };
  if (graphNeighborhoodCache?.key === key) {
    show(graphNeighborhoodCache.result);
    return;
  }
  stopGraphCamera();
  ui.graph.replaceChildren();
  ui.graphStatus.textContent = "Loading graph neighborhood…";
  loadGraphNeighborhood(graphDirectory, getRegionalEntry, {
    root, direction, depth,
    accepts: (name) => {
      const entry = graphDirectory.get(name);
      return declarationAllowed(entry, kind, generated) &&
        (module === "*" || entry.module === module);
    },
  }).then(show).catch((error) => {
    if (revision !== graphRevision || state.page !== "theorem") return;
    console.error(error);
    ui.graphStatus.textContent = "Graph neighborhood could not be loaded.";
    const retry = element("button", "focus-button graph-load-retry", "Retry graph");
    retry.type = "button";
    retry.addEventListener("click", () => { retry.remove(); renderGraph(); });
    ui.detail.append(retry);
  });
}

const importBatch = 80;
let importLimit = importBatch;
let importAspect;
function drawGraph({ preserveView = false, neighborhood = null } = {}) {
  if (!state.root || !state.byName.has(state.root)) return;
  stopGraphCamera();

  if (state.graphKind === "modules") importAspect = ui.graph.clientWidth / Math.max(1, ui.graph.clientHeight);
  const previousView = preserveView ? state.viewBox : null;
  const { levels, truncated, positions, parents, children, branchFor, width, height, cx, cy } = buildGraphScene(state.byName, {
    root: state.root, direction: state.direction, depth: state.depth, accepts: moduleAllowed, neighborhood,
    ...(state.graphKind === "modules" ? {
      maxNodes: importLimit,
      aspect: importAspect,
    } : {}),
  });
  const presentation = createGraphPresentation(state.graphKind);
  const branchNames = [...new Set(branchFor.values())].filter((branch) => branch !== "root");
  state.labelLayoutKey = null;
  document.getElementById("graph-direction-left").textContent = state.direction === "both" ? "Dependencies" : "";
  document.getElementById("graph-direction-right").textContent = state.direction === "both" ? "Used by" : "";
  ui.graph.replaceChildren();
  state.graphBounds = { x: 0, y: 0, width, height };

  const edges = svg("g", { class: "edges" });
  let edgeCount = 0;
  for (const sourceName of levels.keys()) {
    const source = state.byName.get(sourceName);
    const sourcePosition = positions.get(sourceName);
    if (!sourcePosition) continue;
    for (const dependencyName of source.dependencies) {
      if (!levels.has(dependencyName)) continue;
      const targetPosition = positions.get(dependencyName);
      if (!targetPosition) continue;
      const treeEdge = isTreeEdge(sourceName, dependencyName, levels, parents);
      const isWrapper = source.directWrapperOf === dependencyName;
      const typeReference = source.typeDependencies?.includes(dependencyName);
      const valueReference = source.valueDependencies?.includes(dependencyName);
      const branch = edgeBranch(sourceName, dependencyName, levels, branchFor) ?? "cross";
      const path = svg("path", {
        d: curvedEdgePath(sourcePosition, targetPosition, cx, cy),
        fill: "none",
        ...presentation.edge({ tree: treeEdge, wrapper: isWrapper, typeOnly: typeReference && !valueReference,
          branchIndex: Math.max(0, branchNames.indexOf(branch)) }),
        "stroke-linecap": "round",
        "data-branch": branch,
        "data-cross-link": treeEdge ? "false" : "true",
        "data-resting-opacity": presentation.edge({ tree: treeEdge })["stroke-opacity"],
        "data-focused-opacity": presentation.edge({ tree: treeEdge, focused: true })["stroke-opacity"],
        "data-base-opacity": 1,
      });
      const title = svg("title");
      title.textContent = isWrapper
        ? `${sourceName} directly wraps ${dependencyName}`
        : state.graphKind === "modules"
          ? `${sourceName} imports ${dependencyName}`
          : `${sourceName} depends on ${dependencyName} (${[typeReference && "type", valueReference && "body / proof"].filter(Boolean).join(" + ")})`;
      path.append(title);
      edges.append(path);
      edgeCount += 1;
    }
  }
  ui.graph.append(edges);

  const nodes = svg("g", { class: "nodes" });
  const showLeafLabels = levels.size <= 16;
  for (const [name, position] of positions) {
    const entry = state.byName.get(name);
    if (!entry) continue;
    const isRoot = name === state.root;
    const isSelected = name === state.selected;
    const depth = Math.abs(position.level);
    const sign = Math.sign(position.level);
    const branch = branchFor.get(name) ?? "root";
    const highlight = highlightMatches(entry);
    const baseOpacity = highlight === false ? 0.25 : 1;
    const isLeaf = depth > 1 && (children.get(name) ?? []).filter((child) => Math.sign(levels.get(child)) === sign).length === 0;
    const radius = graphNodeRadius({ depth, root: isRoot, selected: isSelected });

    const group = svg("g", {
      class: `node${isRoot ? " node-root" : ""}${isSelected ? " node-selected" : ""}`,
      transform: `translate(${position.x}, ${position.y})`,
      tabindex: 0,
      role: "button",
      "aria-label": name,
      "aria-pressed": String(isSelected),
      "data-branch": branch,
      "data-base-opacity": baseOpacity,
    });
    group.style.opacity = String(baseOpacity);
    if (isRoot || isSelected) group.append(svg("circle", { r: radius + 5, fill: "none", stroke: "#a7c1b0", "stroke-width": 1.5 }));

    const hit = svg("circle", { class: "node-hit", r: Math.max(13, radius + 7), fill: "transparent" });
    const dot = svg("circle", {
      class: "node-dot",
      r: radius,
      ...presentation.node(entry, { root: isRoot, selected: isSelected }),
      "data-kind": entry.kind ?? "module",
    });
    group.append(hit, dot);

    const title = svg("title");
    title.textContent = `${name}\n${entry.kind ?? "module"}\n${entry.module}`;
    group.append(title);

    const select = () => {
      const hadFocus = document.activeElement === group;
      state.selected = name;
      renderDetails(name);
      renderGraph({ preserveView: true });
      if (hadFocus) [...ui.graph.querySelectorAll(".node")].find((node) => node.getAttribute("aria-label") === name)?.focus();
    };
    const emphasize = () => {
      dot.setAttribute("r", String(radius + 2));
      setBranchFocus(isRoot ? null : branch);
    };
    const relax = () => {
      dot.setAttribute("r", String(radius));
      setBranchFocus(null);
    };

    group.addEventListener("click", select);
    group.addEventListener("dblclick", () => focusRoot(name));
    group.addEventListener("keydown", (event) => {
      if (event.key === "Enter" || event.key === " ") {
        event.preventDefault();
        select();
      }
    });
    group.addEventListener("pointerenter", emphasize);
    group.addEventListener("pointerleave", () => {
      if (document.activeElement !== group) relax();
    });
    group.addEventListener("focus", emphasize);
    group.addEventListener("blur", relax);
    nodes.append(group);
    appendNodeLabel(
      group,
      name,
      position,
      isRoot,
      isSelected,
      showLeafLabels && isLeaf,
    );
  }
  ui.graph.append(nodes);

  if (previousView) setGraphViewBox(previousView);
  else fitGraph();
  const graphCounts = state.graphKind === "modules"
    ? `${levels.size} modules · ${edgeCount} imports`
    : `${levels.size} nodes · ${edgeCount} edges`;
  ui.graphStatus.textContent = `${graphCounts}${truncated ? ` · capped at ${levels.size} nodes` : ""}`;
  if (truncated && state.graphKind === "modules") {
    const more = element("button", "import-more", "Show more modules");
    more.type = "button";
    more.addEventListener("click", () => {
      importLimit += importBatch;
      renderGraph();
      ui.viewport.focus({ preventScroll: true });
    });
    ui.graphStatus.append(more);
  }
}

function badge(text, kind = "") {
  const span = document.createElement("span");
  span.className = `badge ${kind}`.trim();
  span.textContent = text;
  return span;
}

function relationSection(title, names) {
  const section = document.createElement("section");
  section.className = "relation-section";
  const { entries } = declarationRelations(names, (name) =>
    state.byName.has(name) || (state.graphKind === "theorems" && graphDirectory?.has(name)));
  section.append(element("h3", "", `${title} (${entries.length})`));
  if (entries.length === 0) {
    section.append(element("p", "muted", "None"));
    return section;
  }
  const list = element("div", "relation-list");
  for (const { name, available } of entries.slice(0, 40)) {
    const button = element("button", "", name);
    button.type = "button";
    if (available) button.addEventListener("click", () => focusRoot(name));
    else {
      button.disabled = true;
      button.title = "This consumer is not available in the declaration catalog";
    }
    list.append(button);
  }
  if (entries.length > 40) list.append(element("p", "muted", `+ ${entries.length - 40} more`));
  section.append(list);
  return section;
}

function renderModuleDetails(entry) {
  ui.detail.replaceChildren();
  ui.detail.append(element("p", "detail-eyebrow", "Lean module"));
  ui.detail.append(element("h2", "", entry.name));
  ui.detail.append(element("p", "docstring", entry.docString));

  const summary = element("div", "overview-summary");
  summary.append(summaryChip(entry.dependencies.length + " project imports"));
  summary.append(summaryChip(entry.dependents.length + " importers"));
  summary.append(summaryChip(entry.externalImportCount + " external imports"));
  ui.detail.append(summary);

  const actions = element("div", "detail-actions");
  if (entry.name !== state.root) {
    const focus = element("button", "focus-button", "Focus graph here");
    focus.type = "button";
    focus.addEventListener("click", () => focusRoot(entry.name));
    actions.append(focus);
  }
  const source = declarationSourceLink(entry);
  if (source) actions.append(source);
  if (actions.childElementCount > 0) ui.detail.append(actions);
  ui.detail.append(relationSection("Imports", entry.dependencies));
  ui.detail.append(relationSection("Imported by", entry.dependents));
}

function renderDetails(name) {
  const entry = state.byName.get(name);
  ui.detail.replaceChildren();
  if (!entry) return;
  if (state.graphKind === "modules") {
    renderModuleDetails(entry);
    return;
  }
  ui.detail.append(element("p", "detail-eyebrow", shortModule(entry.module)));
  ui.detail.append(element("h2", "", entry.name));

  const badges = element("div", "badges");
  badges.append(badge(entry.kind));
  if (entry.generated) badges.append(badge("generated"));
  if (entry.terminal) badges.append(badge("terminal", "terminal"));
  if (entry.compiledConsumerCount === 0) badges.append(badge("zero consumer", "zero"));
  if (entry.singleCompiledConsumer) badges.append(badge("single consumer", "single"));
  if (entry.directWrapperOf !== null) badges.append(badge("direct wrapper", "wrapper"));
  if (entry.retainedMention) badges.append(badge("retained"));
  if (entry.completedMention) badges.append(badge("completed"));
  ui.detail.append(badges);

  const actions = element("div", "declaration-detail-actions");
  if (name !== state.root) {
    const focus = element("button", "focus-button", "Focus graph here");
    focus.type = "button";
    focus.addEventListener("click", () => focusRoot(name));
    actions.append(focus);
  }
  const source = declarationSourceLink(entry);
  if (source) actions.append(source);
  ui.detail.append(element("h3", "", "Statement"));
  ui.detail.append(...declarationStatement(entry));
  if (actions.childElementCount > 0) ui.detail.append(actions);

  if (entry.docString) {
    ui.detail.append(element("h3", "", "Documentation"));
    ui.detail.append(element("p", "docstring", entry.docString));
  }
  if (entry.directWrapperOf !== null) {
    const wrapper = element("p", "wrapper-target");
    wrapper.append("Direct wrapper of ");
    wrapper.append(element("code", "", entry.directWrapperOf));
    ui.detail.append(wrapper);
  }
  ui.detail.append(relationSection("Type dependencies", entry.typeDependencies ?? []));
  ui.detail.append(relationSection("Body / proof dependencies", entry.valueDependencies ?? []));
  ui.detail.append(relationSection("Declaration consumers", entry.dependents));
  if (entry.kind === "theorem" && Number.isInteger(entry.compiledConsumerCount)) {
    ui.detail.append(relationSection("Theorem audit compiled consumers", entry.compiledConsumers));
  }
}

function writeLocation(push, mapBack = false) {
  locationRevision += 1;
  const { path, navigation } = writeExplorerLocation(location.href, state, state.mapSelection);
  if (push) history.pushState(mapBack ? { ...navigation, mapBack } : navigation, "", path);
  else history.replaceState(navigation, "", path);
}

async function focusRoot(name, options = {}) {
  if (state.graphKind === "modules" || moduleOverview) {
    locationRevision += 1;
    if (state.graphKind === "theorems") state.byName = state.theoremByName;
    if (!state.byName.has(name)) {
      ui.searchStatus.textContent = "Declaration is not in the current graph snapshot.";
      return false;
    }
    commitRoot(name, options);
    return true;
  }
  const revision = ++locationRevision;
  const search = searchRevision;
  ui.searchStatus.textContent = "Loading declaration…";
  try {
    await ensureGraphDirectory();
    const entry = moduleOverview ? state.theoremByName.get(name) :
      await getRegionalEntry(name);
    if (revision !== locationRevision || search !== searchRevision ||
        state.graphKind === "modules") return;
    if (!entry) {
      ui.searchStatus.textContent = "Declaration is not in the current graph snapshot.";
      return false;
    }
    state.byName = moduleOverview ? state.theoremByName : new Map([[name, entry]]);
    commitRoot(name, options);
    return true;
  } catch (error) {
    if (revision === locationRevision && search === searchRevision) {
      console.error(error);
      ui.searchStatus.textContent = "Declaration graph could not be loaded. Try again.";
      return false;
    }
  }
}

function commitRoot(name, { historyEntry = true, fromMap = false, returnMap = null, returnBrowse = null } = {}) {
  if (!state.byName.has(name)) return;
  if (state.graphKind === "theorems") {
    if (!historyEntry) {
      state.returnBrowse = returnBrowse;
      state.returnMap = returnMap;
    } else if (state.page === "overview") {
      state.returnBrowse = state.browse;
      state.returnMap = state.mapSelection ?? (fromMap ? name : null);
    }
    state.page = "theorem";
  } else {
    state.page = "imports";
  }
  state.root = name;
  state.selected = name;
  if (state.page === "theorem") state.browse = null;
  ui.search.value = name;
  hideSearchResults();
  setGraphModeChrome();
  renderDetails(name);
  renderGraph();
  if (historyEntry) writeLocation(true);
  if (fromMap) ui.graphMapHeader.heading.focus();
}

function summaryChip(text) {
  return element("span", "summary-chip", text);
}

function regionGroup(moduleName) {
  if (!moduleName || moduleName === "LeanCondensedMatter") return null;
  const canonical = moduleName.startsWith("LeanCondensedMatter.")
    ? moduleName : "LeanCondensedMatter." + moduleName;
  return moduleSummary?.find((group) => group.module !== "LeanCondensedMatter" &&
    (canonical === group.module || canonical.startsWith(group.module + ".")));
}

function loadRegionRows(group) {
  if (!regionRows.has(group.path)) {
    const request = catalogData.region(group).then((entries) =>
      new Map(entries.map((entry) => [entry.name, entry])))
      .catch((error) => { regionRows.delete(group.path); throw error; });
    regionRows.set(group.path, request);
  }
  return regionRows.get(group.path);
}

function ensureGraphDirectory() {
  if (moduleOverview) return Promise.resolve();
  if (!moduleSummary) return Promise.reject(moduleSummaryError);
  if (!directoryRequest) {
    directoryRequest = catalogData.directory(moduleSummary[0].directoryPath).then((entries) => {
      graphDirectory = new Map(entries.map((entry) => [entry.name, entry]));
      populateControls(entries);
    }).catch((error) => { directoryRequest = undefined; throw error; });
  }
  return directoryRequest;
}

async function getRegionalEntry(name) {
  const meta = graphDirectory?.get(name);
  if (!meta) return undefined;
  const group = moduleSummary.find((item) => item.module ===
    meta.module.split(".").slice(0, 2).join("."));
  if (!group?.path) throw new Error("Missing declaration region: " + meta.module);
  const row = (await loadRegionRows(group)).get(name);
  if (!row || row.module !== meta.module || row.kind !== meta.kind ||
      Boolean(row.generated) !== meta.generated) {
    throw new Error("Declaration directory and region disagree: " + name);
  }
  return row;
}

function recordMapChange({ moduleName, selectedName, push, previousView }) {
  if (state.page !== "overview") return;
  const browse = moduleName ?? "LeanCondensedMatter";
  if (state.browse === browse && state.mapSelection === selectedName) return;
  if (push && previousView) {
    history.replaceState({ ...history.state, previousView }, "", location.href);
  }
  const fromMap = selectedName && !state.mapSelection;
  state.browse = browse;
  state.mapSelection = selectedName;
  writeLocation(push, fromMap ? 'map' : true);
}

function backWithinMap() {
  if (!history.state?.mapBack) return false;
  history.back();
  return true;
}

async function loadRegionOverview(group) {
  if (!regionRequests.has(group.path)) {
    const request = loadRegionRows(group).then((entries) => {
      const catalog = [...entries.values()];
      return createModuleOverview({
        catalog,
        modules: state.moduleCatalog.map((entry) => entry.name).filter((name) =>
          name === group.module || name.startsWith(group.module + ".")),
        visibleDeclarations: () => createDeclarationVisibility(catalog, state.kind, state.generated),
        onOpenDeclaration: (name, options) => openRegionDeclaration(name, options),
        onMapStateChange: recordMapChange,
        onMapBack: backWithinMap,
        onReturnToOverview: () => showOverview({ preserveSearch: true }),
      });
    }).catch((error) => {
      regionRequests.delete(group.path);
      throw error;
    });
    regionRequests.set(group.path, request);
  }
  return regionRequests.get(group.path);
}

function openRegionDeclaration(name, options) {
  return focusRoot(name, options);
}

function renderOverviewContent(focusSelection, forceFull = false, transition) {
  const requestedBrowse = state.browse ?? "LeanCondensedMatter";
  const mapSelection = state.mapSelection;
  const showSummary = !forceFull && moduleSummary &&
    requestedBrowse === "LeanCondensedMatter" && !mapSelection;
  const group = !moduleOverview && regionGroup(requestedBrowse);
  if (!moduleOverview && !showSummary && !transition && !forceFull && !composition.currentView()) {
    const status = element("p", "muted", "Loading declaration map…");
    status.setAttribute("role", "status");
    composition.replaceOverview(status);
  }
  composition.renderOverview({
    transition,
    async render() {
      if (!moduleSummary) throw moduleSummaryError;
      if (showSummary) {
        return (frame) => renderModuleSummary(moduleSummary, {
          frame, modules: state.moduleCatalog,
          kind: state.kind, generated: state.generated,
          onOpen: (moduleName, transition) => {
            const previousView = composition.currentView();
            history.replaceState({ ...history.state, previousView }, "", location.href);
            showOverview({ browse: moduleName, forceFull: true, preserveSearch: true, transition });
          },
        });
      }
      if (group?.path) {
        const overview = await loadRegionOverview(group);
        return overview.prepare(requestedBrowse, mapSelection);
      }
      await ensureDeclarations();
      return moduleOverview.prepare(requestedBrowse, mapSelection);
    },
    mounted() {
      if (focusSelection) {
        ui.overview.querySelector(".research-map-detail-title")?.focus({ preventScroll: true });
        ui.overview.querySelector(".map-workspace")?.scrollIntoView({ block: "nearest" });
      }
    },
    unavailable() {
      if (requestedBrowse !== "LeanCondensedMatter" && (moduleSummary || moduleOverview?.hasModule("LeanCondensedMatter"))) {
        state.browse = "LeanCondensedMatter";
        writeLocation(false);
        renderOverviewContent();
        return;
      }
      composition.replaceOverview(element("p", "error-message", "The project module hierarchy is unavailable."));
    },
    failed(error) {
      console.error(error);
      const retry = element("button", "focus-button", "Retry loading declaration map");
      retry.type = "button";
      retry.addEventListener("click", () => {
        if (!moduleSummary) location.reload();
        else renderOverviewContent(focusSelection, true);
      });
      composition.replaceOverview(element("p", "error-message", error instanceof Error ? error.message : String(error)), retry);
    },
  });
}

function showOverview({ historyEntry = true, browse = null, focusFilter = null, mapSelection = null, forceFull = false, preserveSearch = false, transition } = {}) {
  graphRevision += 1;
  locationRevision += 1;
  stopGraphCamera();
  state.graphKind = "theorems";
  state.catalog = state.theoremCatalog;
  state.byName = state.theoremByName;
  state.page = "overview";
  state.root = null;
  state.selected = null;
  state.returnBrowse = null;
  state.returnMap = null;
  state.mapSelection = mapSelection;
  state.viewBox = null;
  state.graphBounds = null;
  state.module = "*";
  ui.module.value = "*";
  ui.direction.value = state.direction;
  ui.depth.value = String(state.depth);
  const requestedBrowse = browse ?? "LeanCondensedMatter";
  state.browse = requestedBrowse !== "LeanCondensedMatter" &&
    (moduleOverview?.hasModule(requestedBrowse) ||
      regionGroup(requestedBrowse))
    ? shortModule(requestedBrowse)
    : "LeanCondensedMatter";
  if (!preserveSearch) ui.search.value = "";
  hideSearchResults();
  setGraphModeChrome(focusFilter);
  ui.graphStatus.textContent = "";
  ui.detail.replaceChildren();
  renderOverviewContent(mapSelection && !focusFilter, forceFull, transition);
  if (historyEntry) writeLocation(true, forceFull && mapSelection ? "map" : forceFull);
}

function showModuleImports({ historyEntry = true, moduleName = null, depth = state.depth } = {}) {
  if (state.moduleCatalog.length === 0) return;
  graphRevision += 1;
  locationRevision += 1;
  if (state.page === "theorem") {
    state.browse = state.returnBrowse;
    state.mapSelection = state.returnMap;
  }
  const selectedModule = moduleName && state.moduleByName.has(moduleName)
    ? moduleName
    : state.moduleByName.has("LeanCondensedMatter") ? "LeanCondensedMatter" : state.moduleCatalog[0].name;
  state.graphKind = "modules";
  state.catalog = state.moduleCatalog;
  state.byName = state.moduleByName;
  state.page = "imports";
  state.depth = [1, 2, 3, 4].includes(Number(depth)) ? Number(depth) : 1;
  importLimit = importBatch;
  state.root = selectedModule;
  state.selected = selectedModule;
  state.module = "*";
  state.viewBox = null;
  state.graphBounds = null;
  ui.module.value = "*";
  ui.direction.value = state.direction;
  ui.depth.value = String(state.depth);
  ui.search.value = "";
  hideSearchResults();
  setGraphModeChrome();
  renderDetails(selectedModule);
  renderGraph();
  if (historyEntry) writeLocation(true);
}

function populateControls(entries = state.theoremCatalog) {
  const selected = state.module;
  while (ui.module.options.length > 1) ui.module.remove(1);
  const modules = [...new Set(entries.map((entry) => entry.module))].sort((a, b) => a.localeCompare(b));
  for (const moduleName of modules) {
    const option = document.createElement("option");
    option.value = moduleName;
    option.textContent = shortModule(moduleName);
    ui.module.append(option);
  }
  ui.module.value = selected;
}

function updateSearchActive(reveal = false) {
  const results = [...ui.searchResults.querySelectorAll(".search-result")];
  results.forEach((button, index) => {
    const active = index === state.searchIndex;
    button.classList.toggle("active", active);
    button.setAttribute("aria-selected", String(active));
  });
  const active = results[state.searchIndex];
  if (active && reveal) active.scrollIntoView({ block: "nearest", inline: "nearest" });
  if (active) ui.search.setAttribute("aria-activedescendant", active.id);
  else ui.search.removeAttribute("aria-activedescendant");
}

async function renderSearchResults() {
  const revision = ++searchRevision;
  const query = ui.search.value.trim();
  if (!query) {
    hideSearchResults();
    return;
  }
  let entries;
  if (state.graphKind !== "modules" && !moduleOverview) {
    ui.searchStatus.textContent = "Loading declaration search…";
    ui.searchResults.hidden = true;
    ui.search.setAttribute("aria-expanded", "false");
    ui.search.removeAttribute("aria-activedescendant");
    state.searchResults = [];
    state.searchIndex = -1;
    try {
      const searchEntries = await catalogData.search();
      if (revision !== searchRevision || state.graphKind === "modules" ||
          ui.search.value.trim() !== query) return;
      if (!moduleOverview) entries = searchEntries.filter((entry) =>
        declarationAllowed(entry, state.kind, state.generated));
    } catch (error) {
      if (revision === searchRevision) {
        ui.searchStatus.textContent = "Declaration search could not be loaded. Try again.";
        console.error(error);
      }
      return;
    }
  }
  entries ??= state.graphKind === "modules" ? state.catalog : visibleDeclarations().entries;
  state.searchResults = searchCatalog(entries, query, SEARCH_LIMIT);
  ui.searchStatus.textContent = query && state.searchResults.length === 0
    ? state.graphKind === "modules" ? "No matching modules." : "No matches. Try a declaration name, module, or another keyword."
    : "";
  state.searchIndex = state.searchResults.length > 0 ? 0 : -1;
  ui.searchResults.replaceChildren();
  if (!query || state.searchResults.length === 0) {
    hideSearchResults({ keepStatus: true });
    return;
  }
  state.searchResults.forEach((entry, index) => {
    const button = element("button", "search-result");
    button.type = "button";
    button.id = `search-result-${index}`;
    button.tabIndex = -1;
    button.setAttribute("role", "option");
    const name = element("strong", "", entry.name);
    const label = element("span", "search-result-label");
    label.append(name);
    if (state.graphKind !== "modules" && entry.kind) {
      label.append(element("span", "search-result-kind", entry.kind));
    }
    button.append(label);
    const context = state.graphKind === "modules" ? "" : shortModule(entry.module);
    const description = [context, entry.docString?.trim()].filter(Boolean).join(" · ");
    if (description) button.append(element("small", "", description));
    button.addEventListener("click", () => openSearchResult(entry));
    button.addEventListener("mousemove", () => {
      state.searchIndex = index;
      updateSearchActive();
    });
    ui.searchResults.append(button);
  });
  ui.searchResults.hidden = false;
  ui.searchResults.scrollTop = 0;
  ui.search.setAttribute("aria-expanded", "true");
  updateSearchActive();
}

function hideSearchResults({ keepStatus = false } = {}) {
  searchRevision += 1;
  if (!keepStatus) ui.searchStatus.textContent = "";
  ui.searchResults.hidden = true;
  ui.search.setAttribute("aria-expanded", "false");
  ui.search.removeAttribute("aria-activedescendant");
  state.searchResults = [];
  state.searchIndex = -1;
}

function openSearchResult(entry) {
  if (state.graphKind === "modules") return focusRoot(entry.name);
  const search = { query: ui.search.value, index: state.searchIndex, top: ui.searchResults.scrollTop };
  history.replaceState({ ...history.state, search, previousView: composition.currentView() }, "", location.href);
  showOverview({ browse: entry.module, mapSelection: entry.name, preserveSearch: true, forceFull: true });
}

function openActiveSearchResult() {
  const entry = state.searchResults[state.searchIndex] ?? state.searchResults[0];
  if (entry) openSearchResult(entry);
}

async function restoreLocation() {
  const revision = ++locationRevision;
  const params = new URLSearchParams(location.search);
  const imports = params.get("view") === "imports" && state.moduleCatalog.length > 0;
  const requestedBrowse = params.get("browse");
  const scopedGroup = requestedBrowse && regionGroup(requestedBrowse);
  const scoped = !location.hash && scopedGroup?.path;
  const needsDeclarations = !imports && !scoped && (location.hash || params.has("browse") ||
    params.has("module") || params.has("declaration") || history.state?.mapSelection);
  let scopedOverview;
  if (scoped && !moduleOverview) {
    try {
      scopedOverview = await loadRegionOverview(scopedGroup);
    } catch (error) {
      if (revision === locationRevision) {
        console.error(error);
        showOverview({ historyEntry: false, browse: requestedBrowse });
      }
      return;
    }
    if (revision !== locationRevision) return;
  }
  if (needsDeclarations && !moduleOverview) {
    try {
      if (!moduleSummary) throw moduleSummaryError;
      if (location.hash) await ensureGraphDirectory();
      else await ensureDeclarations();
    } catch (error) {
      if (revision === locationRevision) {
        console.error(error);
        showOverview({ historyEntry: false });
        ui.searchStatus.textContent = "Declaration link could not be loaded. Reload to retry.";
      }
      return;
    }
    if (revision !== locationRevision) return;
  }
  const route = readExplorerLocation(location, history.state, {
    hasImports: state.moduleCatalog.length > 0,
    hasImport: (name) => state.moduleByName.has(name),
    hasDeclaration: (name) => state.theoremByName.has(name) ||
      Boolean(graphDirectory?.has(name)) || Boolean(scopedOverview?.hasDeclaration(name)),
    hasModule: (name) => name === "LeanCondensedMatter" || moduleOverview?.hasModule(name) ||
      Boolean(scopedOverview?.hasModule(name)),
    hasGraphModule: (name) => moduleOverview ? state.theoremCatalog.some((entry) => entry.module === name)
      : Boolean(graphDirectory && [...graphDirectory.values()].some((entry) => entry.module === name)),
  });
  state.direction = route.direction;
  state.depth = route.depth;
  if (route.page === "imports") {
    showModuleImports({ historyEntry: false, moduleName: route.root, depth: route.depth });
  } else if (route.page === "theorem") {
    state.graphKind = "theorems";
    state.catalog = state.theoremCatalog;
    state.byName = state.theoremByName;
    state.module = route.module;
    ui.direction.value = state.direction;
    ui.depth.value = String(state.depth);
    ui.module.value = state.module;
    const opened = await focusRoot(route.root, { historyEntry: false, returnMap: route.returnMap, returnBrowse: route.returnBrowse });
    if (opened === false && state.page !== "theorem") {
      showOverview({ historyEntry: false });
      ui.searchStatus.textContent = "Declaration link could not be loaded. Reload to retry.";
    }
  } else {
    showOverview({ historyEntry: false, browse: route.browse, mapSelection: route.mapSelection });
  }
  const search = history.state?.search;
  if (route.canonicalize) writeLocation(false);
  if (search?.query && state.graphKind !== "modules") {
    ui.search.value = search.query;
    await renderSearchResults();
    if (ui.search.value !== search.query || !state.searchResults.length) return;
    ui.search.focus({ preventScroll: true });
    state.searchIndex = Math.min(search.index, state.searchResults.length - 1);
    ui.searchResults.scrollTop = search.top;
    updateSearchActive();
  }
}

function bindGraphNavigation() {
  new ResizeObserver(() => {
    if (!state.viewBox || ui.viewport.hidden) return;
    const aspect = ui.graph.clientWidth / Math.max(1, ui.graph.clientHeight);
    if (state.graphKind === "modules" && Math.abs(aspect - importAspect) > .1 &&
        state.viewBox.width === state.graphBounds?.width) drawGraph();
    else setGraphViewBox({ ...state.viewBox });
  }).observe(ui.viewport);
  document.getElementById("graph-fit").addEventListener("click", resetGraphCamera);
  ui.viewport.addEventListener("keydown", (event) => {
    if (event.target !== ui.viewport || !state.viewBox) return;
    const shifts = { ArrowLeft: [-0.1, 0], ArrowRight: [0.1, 0], ArrowUp: [0, -0.1], ArrowDown: [0, 0.1] };
    if (shifts[event.key]) {
      event.preventDefault();
      stopGraphCamera();
      const [dx, dy] = shifts[event.key];
      setGraphViewBox({ ...state.viewBox, x: state.viewBox.x + dx * state.viewBox.width, y: state.viewBox.y + dy * state.viewBox.height });
    } else if (event.key === "0" || event.key === "Escape") {
      event.preventDefault();
      resetGraphCamera();
    } else {
      const factor = zoomFactorForKey(event.key);
      if (!factor) return;
      event.preventDefault();
      zoomGraph(factor);
    }
  });
  ui.viewport.addEventListener("wheel", (event) => {
    const factor = zoomFactorForWheel(event);
    if (!state.root || !factor) return;
    event.preventDefault();
    zoomGraph(factor, event.clientX, event.clientY);
  }, { passive: false });

  bindPinchZoom(ui.viewport, () => {
    state.drag = null;
    ui.viewport.classList.remove("dragging");
  }, zoomGraph);
  ui.viewport.addEventListener("pointerdown", (event) => {
    if (event.isPrimary === false) return;
    if (!state.viewBox || event.target.closest?.(".node")) return;
    stopGraphCamera();
    ui.viewport.setPointerCapture(event.pointerId);
    state.drag = { pointerId: event.pointerId, x: event.clientX, y: event.clientY, viewBox: { ...state.viewBox } };
    ui.viewport.classList.add("dragging");
  });
  ui.viewport.addEventListener("pointermove", (event) => {
    if (!state.drag || event.pointerId !== state.drag.pointerId) return;
    const rect = ui.graph.getBoundingClientRect();
    const dx = (event.clientX - state.drag.x) * state.drag.viewBox.width / Math.max(1, rect.width);
    const dy = (event.clientY - state.drag.y) * state.drag.viewBox.height / Math.max(1, rect.height);
    setGraphViewBox({ ...state.drag.viewBox, x: state.drag.viewBox.x - dx, y: state.drag.viewBox.y - dy });
  });
  const endDrag = (event) => {
    if (!state.drag || event.pointerId !== state.drag.pointerId) return;
    state.drag = null;
    ui.viewport.classList.remove("dragging");
  };
  ui.viewport.addEventListener("pointerup", endDrag);
  ui.viewport.addEventListener("pointercancel", endDrag);
}

function bindEvents() {
  document.querySelector(".skip-link").addEventListener("click", (event) => {
    event.preventDefault();
    document.getElementById("explorer-content").focus();
  });
  for (const filter of [ui.kindFilter, ui.generatedFilter]) {
    filter.addEventListener("change", () => {
      state.kind = ui.kindFilter.value;
      state.generated = ui.generatedFilter.checked;
      if (state.page === "overview") showOverview({
        historyEntry: false, browse: state.browse, mapSelection: state.mapSelection,
        focusFilter: document.activeElement === filter ? filter : null,
      });
      else if (state.root) renderGraph();
      renderSearchResults();
    });
  }
  ui.overviewLink.addEventListener("click", () => {
    if (state.page === "theorem") showOverview({ browse: state.returnBrowse, mapSelection: state.returnMap });
    else showOverview({ browse: state.browse, mapSelection: state.mapSelection });
  });
  ui.backToMap.addEventListener("click", () => ui.overviewLink.click());
  ui.moduleImportsLink.addEventListener("click", () => showModuleImports());
  ui.overviewLink.parentElement.addEventListener("keydown", (event) => {
    if (!["ArrowLeft", "ArrowRight", "Home", "End"].includes(event.key)) return;
    const tabs = [ui.overviewLink, ui.moduleImportsLink].filter((tab) => !tab.disabled);
    const index = tabs.indexOf(event.target);
    if (index < 0) return;
    event.preventDefault();
    const next = event.key === "Home" ? tabs[0] : event.key === "End" ? tabs.at(-1)
      : tabs[(index + (event.key === "ArrowRight" ? 1 : -1) + tabs.length) % tabs.length];
    if (next !== event.target) next.click();
    next.focus();
  });
  ui.search.addEventListener("input", renderSearchResults);
  ui.searchForm.addEventListener("focusout", (event) => {
    if (event.relatedTarget && !ui.searchForm.contains(event.relatedTarget)) hideSearchResults();
  });
  ui.search.addEventListener("focus", () => { if (ui.searchResults.hidden && ui.search.value.trim()) renderSearchResults(); });
  ui.search.addEventListener("keydown", (event) => {
    if (event.isComposing) return;
    if (ui.searchResults.hidden) {
      if (event.key === "Escape") {
        event.preventDefault();
        hideSearchResults();
      }
      if (event.key === "ArrowDown" && ui.search.value.trim()) {
        event.preventDefault();
        renderSearchResults();
      }
      return;
    }
    if (event.key === "ArrowDown") {
      event.preventDefault();
      state.searchIndex = Math.min(state.searchResults.length - 1, state.searchIndex + 1);
      updateSearchActive(true);
    } else if (event.key === "ArrowUp") {
      event.preventDefault();
      state.searchIndex = Math.max(0, state.searchIndex - 1);
      updateSearchActive(true);
    } else if (event.key === "Enter") {
      event.preventDefault();
      openActiveSearchResult();
    } else if (event.key === "Escape") {
      event.preventDefault();
      hideSearchResults();
    }
  });
  ui.searchForm.addEventListener("submit", async (event) => {
    event.preventDefault();
    const query = ui.search.value.trim();
    const mode = state.graphKind;
    if (state.searchResults.length === 0) await renderSearchResults();
    if (query === ui.search.value.trim() && mode === state.graphKind) openActiveSearchResult();
  });
  document.addEventListener("pointerdown", (event) => {
    if (!ui.searchForm.contains(event.target)) hideSearchResults();
  });

  ui.direction.addEventListener("change", () => {
    state.direction = ui.direction.value;
    if (state.root) renderGraph();
    writeLocation(false);
  });
  ui.depth.addEventListener("change", () => {
    state.depth = Number(ui.depth.value);
    if (state.root) renderGraph();
    writeLocation(false);
  });
  ui.module.addEventListener("change", () => {
    if (!state.root) return;
    state.module = ui.module.value;
    renderGraph();
    writeLocation(false);
  });
  for (const input of ui.highlightInputs) {
    input.addEventListener("change", () => {
      if (input.checked) state.highlights.add(input.dataset.highlight);
      else state.highlights.delete(input.dataset.highlight);
      if (state.root) renderGraph({ preserveView: true });
    });
  }
  window.addEventListener("popstate", restoreLocation);
  bindGraphNavigation();
}

function ensureDeclarations() {
  if (!declarationRequest) {
    declarationRequest = Promise.all(moduleSummary.map(loadRegionRows)).then((regions) => {
      const entries = regions.flatMap((region) => [...region.values()]);
      const byName = new Map(entries.map((entry) => [entry.name, entry]));
      if (!entries.length || byName.size !== entries.length) {
        throw new Error("invalid combined declaration regions");
      }
      state.theoremCatalog = entries.sort((a, b) => a.name.localeCompare(b.name));
      state.theoremByName = byName;
      visibilityKey = undefined;
      if (state.graphKind === "theorems") {
        state.catalog = state.theoremCatalog;
        state.byName = state.theoremByName;
      }
      moduleOverview = createModuleOverview({
        catalog: state.theoremCatalog,
        visibleDeclarations,
        modules: ["LeanCondensedMatter", ...state.moduleCatalog.map((entry) => entry.name)],
        onOpenDeclaration: (name, options) => focusRoot(name, options),
        onMapStateChange: recordMapChange,
        onMapBack: backWithinMap,
      });
      populateControls();
    }).catch((error) => {
      declarationRequest = undefined;
      throw error;
    });
  }
  return declarationRequest;
}

async function loadModuleImports() {
  try {
    const modulesResponse = await fetch(MODULES_URL, { cache: "no-store" });
    if (!modulesResponse.ok) throw new Error("failed to load module imports: " + modulesResponse.status);
    const moduleData = await modulesResponse.json();
    state.moduleCatalog = buildModuleGraphCatalog(moduleData.modules).catalog;
    state.moduleByName = new Map(state.moduleCatalog.map((entry) => [entry.name, entry]));
  } catch (error) {
    console.error(error);
    ui.moduleImportsLink.disabled = true;
    ui.moduleImportsLink.title = "Module import data is unavailable.";
  }
}

async function main() {
  const [summary] = await Promise.all([
    catalogData.overview().catch((error) => {
      moduleSummaryError = error;
      console.error(error);
      return null;
    }),
    loadModuleImports(),
  ]);
  moduleSummary = summary;
  bindEvents();
  await restoreLocation();
}

main().catch((error) => {
  console.error(error);
  ui.graphStatus.textContent = "Failed to load declaration graph.";
  const message = element("p", "error-message", error instanceof Error ? error.message : String(error));
  composition.show("overview");
  const retry = element("button", "focus-button", "Reload Explorer");
  retry.type = "button";
  retry.addEventListener("click", () => location.reload());
  composition.replaceOverview(message, retry);
});
