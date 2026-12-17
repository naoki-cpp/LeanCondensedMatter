import { bindPinchZoom } from "./pinch-zoom.js";
import { beginModuleTransition, returnToModuleDisk } from "./map-transition.js";
import { catalogData } from "./catalog-data.js";
import { appendRoadmapLinks } from "./roadmap-links.js";
import { DEFINITION_KINDS } from "./declaration-model.js";
import { MAP_NODE_COLORS } from "./graph-style.js";
import { createMapNavigation } from "./map-navigation.js";
import { createMapScene } from "./map-scene.js";
import { addMapSearchSlot, createMapHeader } from "./map-header.js";
import { canAnimateCamera, createCameraFrames, zoomFactorForKey, zoomFactorForWheel } from "./map-zoom.js";
import { declarationRelations, declarationSourceLink, declarationStatement } from "./declaration-details.js";

const defaultWidth = 960;
const height = 670;
const categories = [
  ["Theorems", MAP_NODE_COLORS.blue, (entry) => entry.kind === "theorem"],
  ["Definitions", MAP_NODE_COLORS.green, (entry) => DEFINITION_KINDS.has(entry.kind)],
  ["Other declarations", "#dfbd86", () => true],
];

function element(tag, className, text = "") {
  const node = document.createElement(tag);
  node.className = className;
  node.textContent = text;
  return node;
}

function button(text, action, className = "") {
  const control = element("button", className, text);
  control.type = "button";
  control.addEventListener("click", action);
  return control;
}

const narrowMap = () => Boolean(window.matchMedia?.("(max-width: 760px)").matches);

function identifier(tag, className, name) {
  const node = element(tag, className);
  for (const [index, part] of name.split(/(?<=[._])/u).entries()) {
    if (index) node.append(element("wbr"));
    node.append(part);
  }
  return node;
}

function sheetHeader(panel, label, close) {
  const header = element("div", "map-sheet-header");
  let swiped = false;
  const toggle = button(label, event => {
    if (!swiped || !event.detail) expand(toggle.getAttribute("aria-expanded") !== "true");
    swiped = false;
  }, "map-sheet-handle");
  const dismiss = button("×", close, "map-sheet-dismiss");
  dismiss.setAttribute("aria-label", "Close " + label);
  function expand(value) {
    panel.classList.toggle("is-expanded", value);
    toggle.setAttribute("aria-expanded", String(value));
    toggle.setAttribute("aria-label", (value ? "Collapse " : "Expand ") + label);
  }
  expand(false);
  let start;
  toggle.addEventListener("pointerdown", event => {
    swiped = false;
    start = event.clientY;
    toggle.setPointerCapture(event.pointerId);
  });
  toggle.addEventListener("pointercancel", () => { start = undefined; });
  toggle.addEventListener("pointerup", event => {
    if (start === undefined) return;
    const dy = event.clientY - start;
    start = undefined;
    if (Math.abs(dy) < 32) return;
    swiped = true;
    if (dy > 0 && toggle.getAttribute("aria-expanded") === "false") close();
    else expand(dy < 0);
  });
  header.append(toggle, dismiss);
  return header;
}

function createMapFrame() {
  const section = element("section", "research-map explorer-map-theme explorer-map-frame");
  const { header, heading, status: declarationCount } = createMapHeader();
  const controlsSlot = element("div", "map-controls-slot");
  heading.id = "research-map-title";
  section.setAttribute("aria-labelledby", heading.id);
  const legend = element("ul", "research-map-legend");
  for (const [label, color] of categories) {
    const item = element("li", "");
    const dot = element("i", "");
    dot.style.backgroundColor = color;
    dot.setAttribute("aria-hidden", "true");
    item.append(dot, document.createTextNode(label));
    legend.append(item);
  }
  const toolbar = element("div", "");
  addMapSearchSlot(toolbar);
  const controls = element("div", "graph-view-controls");
  controls.setAttribute("role", "group");
  controls.setAttribute("aria-label", "Map view");
  const actions = {};
  const parentControl = button("↶", () => actions.back(), "map-navigation-button");
  const home = button("⌂", () => actions.home(), "map-navigation-button");
  controls.append(parentControl, home);
  toolbar.append(controls);
  const surface = element("div", "map-surface");
  const footer = element("div", "map-footer");
  const workspace = element("div", "map-workspace");
  const map = element("div", "map-content");
  const path = element("div", "map-path");
  map.append(toolbar, surface, legend);
  workspace.append(map);
  section.append(header, workspace, path, controlsSlot, footer);
  return { section, heading, declarationCount, legend, surface, footer, workspace, path, map,
    actions, parentControl, home };
}

export function renderResearchMap(hierarchy, {
  onOpenDeclaration, onRegionChange, breadcrumb, header: overviewHeader, catalog,
  onReturnToOverview, selectedName, initialModule, onMapStateChange, onMapBack, onOpenModule, frame = createMapFrame(),
}) {
  const aggregate = Boolean(onOpenModule);
  const empty = !hierarchy.root.visibleCounts.total;
  const rootName = hierarchy.root.name;
  let width = defaultWidth;
  const { section, heading, declarationCount, legend, surface, footer,
    actions, parentControl, home } = frame;
  const stage = element("div", "research-map-stage explorer-map-stage");
  const canvas = element("canvas", "");
  canvas.tabIndex = 0;
  canvas.setAttribute("aria-label", aggregate
    ? "Declaration map. Choose a module by its label. Arrow keys pan, plus and minus zoom, zero resets."
    : "Declaration map. Arrow keys pan, plus and minus zoom, zero resets. Use [ and ] to preview visible points, Enter to open, Escape to dismiss.");
  // The summary has only module marks. Keep the canvas as the shared gesture
  // surface without allocating a drawing buffer for individual declarations.
  const ctx = aggregate ? null : canvas.getContext("2d");
  if (ctx) {
    canvas.width = width * 2;
    canvas.height = height * 2;
  }
  const detail = element("section", "research-map-detail");
  const selectionLabel = element("span", "map-selection-label");
  selectionLabel.hidden = true;
  const guide = element("span", "map-gesture-guide");
  guide.hidden = true;
  function dismissGuide() {
    if (guide.hidden) return;
    guide.hidden = true;
    try { window.localStorage?.setItem("explorer.zoomGuideSeen", "1"); } catch {}
  }
  detail.hidden = true;
  const hint = aggregate
    ? "Choose a module to explore its declarations. Circle area shows the number of declarations."
    : "Choose a module label to zoom in, or a dot to inspect a declaration.";
  const preview = element("p", "research-map-preview", hint);
  preview.setAttribute("aria-live", "off");
  const picker = element("details", "research-map-picker");
  const caption = element("summary", "", "Choose a declaration");
  const select = element("select", "");
  select.setAttribute("aria-label", "Choose a declaration in the current map");
  picker.append(caption, select);
  let pickerPopulated = false;
  let scene = createMapScene(hierarchy, width, height);
  const marks = new Map();
  const labels = new Map();
  const colors = new Map(scene.points.map(({ entry }) => [entry, categories.find(([, , matches]) => matches(entry))[1]]));

  const regionHint = element("span", "map-gesture-guide");
  regionHint.hidden = true;
  let highlighted;
  function highlightRegion(region) {
    if (highlighted === region || (!highlighted && !region)) return;
    highlighted = region;
    for (const [other, mark] of marks) {
      const imports = region?.module.imports?.has(other.module);
      const consumer = other.module.imports?.has(region?.module);
      mark.style.outlineColor = !region ? "" : other === region ? "#fff" :
        imports && consumer ? "#f1cb82" : imports ? "#8dceb1" : consumer ? "#90bed2" : "";
      mark.style.outlineWidth = region && (other === region || imports || consumer) ? "3px" : "";
      mark.style.opacity = region && other !== region && !imports && !consumer ? ".48" : "";
    }
    regionHint.hidden = !region;
    if (region) {
      const { definitions, theorems } = region.module.visibleCounts;
      regionHint.textContent = region.name + " · " + definitions.toLocaleString("en") + " definitions · " +
        theorems.toLocaleString("en") + " theorems";
      if (aggregate && region.module.imports?.size) regionHint.textContent += " · Imports " + [...region.module.imports].map(item => item.name).join(", ");
    }
    draw();
  }

  function makeLabel(region) {
    const { name } = region;
    const label = button(name, () => openRegion(region), "research-map-region");
    label.addEventListener("pointerenter", event => { if (event.pointerType !== "touch") highlightRegion(region); });
    label.addEventListener("pointerleave", () => highlightRegion(null));
    label.addEventListener("focus", () => highlightRegion(region));
    label.addEventListener("blur", () => highlightRegion(null));
    const { total, definitions, theorems } = region.module.visibleCounts;
    label.setAttribute("aria-label", `${name}, ${total} declarations, ${theorems} theorems, ${definitions} definitions`);
    if (aggregate) {
      label.append(element("small", "", total.toLocaleString("en")));
      const mark = element("i", "research-map-share");
      mark.setAttribute("aria-hidden", "true");
      const first = 100 * theorems / total;
      const second = 100 * (theorems + definitions) / total;
      mark.style.background = "conic-gradient(" + categories[0][1] + " 0 " + first + "%, " +
        categories[1][1] + " " + first + "% " + second + "%, " + categories[2][1] + " " + second + "% 100%)";
      marks.set(region, mark);
      stage.append(mark);
    }
    return label;
  }
  function showDeclarationCount({ definitions, proved, missingAxiomData }) {
    const totals = [
      `${definitions.toLocaleString("en")} definition${definitions === 1 ? "" : "s"}`,
      `${proved.toLocaleString("en")} proved theorem${proved === 1 ? "" : "s"}`,
    ];
    if (missingAxiomData) {
      totals.push(`${missingAxiomData.toLocaleString("en")} theorem${missingAxiomData === 1 ? "" : "s"} without axiom data`);
    }
    declarationCount.textContent = totals.join(" · ");
  }
  const connectionDetails = element("details", "research-map-connections");
  let shownBundles;
  function showConnectionCounts(connections) {
    if (shownBundles === connections) return;
    shownBundles = connections;
    connectionDetails.hidden = connections.length === 0;
    const list = element("ul", "");
    for (const { a, b, ab, ba } of connections) {
      const directions = [];
      if (ab) directions.push(`${a.name} → ${b.name}: ${ab.toLocaleString("en")}`);
      if (ba) directions.push(`${b.name} → ${a.name}: ${ba.toLocaleString("en")}`);
      list.append(element("li", "", directions.join(" · ")));
    }
    connectionDetails.replaceChildren(element("summary", "", "Dependencies between submodules"), list);
  }
  let navigation = createMapNavigation(width, height);
  const screen = (x, y) => navigation.screen(x, y);
  const pointOnScreen = (point) => navigation.pointOnScreen(point);
  let emptyModule = null;
  actions.back = () => {
    if (onMapBack?.()) return;
    if (emptyModule) return browseMap(emptyModule.split(".").slice(0, -1).join(".") || rootName);
    if (navigation.active?.parent) openRegion(navigation.active.parent);
    else returnToWholeMap();
  };
  let hovered = null;
  const hoverLabel = button("", () => openPoint(hovered, true), "research-map-hover");
  hoverLabel.hidden = true;
  const choices = element("div", "research-map-choices");
  choices.hidden = true;
  function showChoices(points, y, region) {
    hovered = points[0];
    draw();
    hoverLabel.hidden = true;
    const header = sheetHeader(choices, points.length + " nearby declarations", dismissChoices);
    choices.replaceChildren(header);
    if (region) choices.append(button("Zoom into " + region.name, () => openRegion(region)));
    for (const point of points) {
      const parts = point.entry.name.split(".");
      const option = button(parts.pop(), () => openPoint(point, true));
      option.append(element("small", "", [point.entry.kind, parts.join(".")].filter(Boolean).join(" · ")));
      choices.append(option);
    }
    choices.style.top = y > height / 2 ? "8px" : "auto";
    choices.style.bottom = y > height / 2 ? "auto" : "8px";
    choices.hidden = false;
    choices.scrollTop = 0;
  }
  function dismissChoices() {
    hovered = null;
    draw();
    canvas.focus({ preventScroll: true });
  }
  function closeDetail() {
    if (window.history?.state?.mapBack === 'map' && onMapBack?.()) return;
    navigation.deselect();
    hovered = null;
    clearSelection();
    draw();
    publishSelection(false);
    canvas.focus({ preventScroll: true });
  }
  function dismissPreview(event) {
    if (event.key === "Escape" && !hovered && !detail.hidden && !stage.hidden && !event.target?.closest?.("input, select, textarea")) {
      event.preventDefault();
      closeDetail();
      return;
    }
    if (event.key !== "Escape" || !hovered) return;
    event.preventDefault();
    if (document.activeElement === hoverLabel) canvas.focus({ preventScroll: true });
    hovered = null;
    draw();
  }
  hoverLabel.setAttribute("aria-live", "polite");
  hoverLabel.title = "Open declaration";
  let previewTimer;
  let previewPoint;
  function updatePreview(point) {
    if (previewPoint === point) return;
    choices.hidden = true;
    previewPoint = point;
    clearTimeout(previewTimer);
    hoverLabel.hidden = !point;
    if (!point) return;
    const entry = point.entry;
    function show(presentation) {
      const result = presentation?.structuredStatement?.conclusion?.text ??
        presentation?.statement ?? entry.statement ?? "";
      hoverLabel.textContent = entry.kind + " · " + entry.name +
        (result ? "\n" + result.slice(0, 150) + (result.length > 150 ? "…" : "") : "");
    }
    show(entry);
    if (catalogData.hasDeferredStatement(entry)) {
      previewTimer = setTimeout(async () => {
        const presentation = await catalogData.presentation(entry).catch(() => null);
        if (hovered === point && presentation && hoverLabel.isConnected) {
          show(presentation);
          draw();
        }
      }, 250);
    }
  }
  let drag = null;
  const camera = createCameraFrames();

  function animateCamera() {
    if (navigation.animating) camera.start(stepCamera);
    else camera.stop();
  }

  function stepCamera(now) {
    if (!section.isConnected || section.closest("[hidden]")) {
      navigation.stop();
      return false;
    }
    navigation.step(now);
    draw();
    return navigation.animating;
  }

  function stopCamera() {
    navigation.stop();
    animateCamera();
  }

  function line(from, to, color) {
    const [x, y] = pointOnScreen(from);
    const [tx, ty] = pointOnScreen(to);
    const angle = Math.atan2(ty - y, tx - x);
    const endX = tx - 7 * Math.cos(angle);
    const endY = ty - 7 * Math.sin(angle);
    ctx.strokeStyle = color;
    ctx.beginPath();
    ctx.moveTo(x, y);
    ctx.lineTo(endX, endY);
    ctx.lineTo(endX - 7 * Math.cos(angle - .5), endY - 7 * Math.sin(angle - .5));
    ctx.moveTo(endX, endY);
    ctx.lineTo(endX - 7 * Math.cos(angle + .5), endY - 7 * Math.sin(angle + .5));
    ctx.stroke();
  }

  function placeLabels(frame) {
    const visible = new Set(frame.labels);
    for (const [region, label] of labels) {
      if (!visible.has(region)) {
        label.remove();
        labels.delete(region);
      }
    }
    for (const region of frame.labels) {
      if (!labels.has(region)) {
        const label = makeLabel(region);
        labels.set(region, label);
        stage.append(label);
      }
      labels.get(region).hidden = false;
    }
    const stageWidth = stage.clientWidth;
    const stageHeight = stage.clientHeight;
    const measured = frame.labels.map((region) => {
      const label = labels.get(region);
      return { region, label, w: label.offsetWidth, h: label.offsetHeight };
    });
    const placed = [];
    for (const { region, label, w, h } of measured) {
      const [x, y] = screen(region.x, region.y + region.radius);
      if (!stageWidth || !stageHeight) continue;
      const anchorX = x / width * stageWidth;
      const mark = marks.get(region);
      if (mark) {
        mark.style.left = anchorX + "px";
        mark.style.top = screen(region.x, region.y)[1] / height * stageHeight + "px";
        mark.style.width = (2 * region.radius * navigation.view.zoom / height * stageHeight) + "px";
      }
      const anchorY = y / height * stageHeight;
      const [, above] = screen(region.x, region.y - region.radius);
      const candidates = [anchorY + 6, above / height * stageHeight - h - 6, anchorY + h + 10];
      const center = Math.max(w / 2 + 4, Math.min(stageWidth - w / 2 - 4, anchorX));
      const left = center - w / 2;
      const top = candidates.map((value) => Math.max(4, Math.min(stageHeight - h - 4, value)))
        .find((value) => placed.every((box) => left >= box.right + 4 || left + w + 4 <= box.left ||
          value >= box.bottom + 4 || value + h + 4 <= box.top));
      label.hidden = top === undefined;
      if (top === undefined) continue;
      label.style.left = `${center}px`;
      label.style.top = `${top}px`;
      placed.push({ left, right: left + w, top, bottom: top + h });
    }
  }

  function draw() {
    const { selected, view } = navigation;
    const frame = scene.frame(navigation);
    updatePreview(hovered);
    if (hovered) {
      const [x, y] = pointOnScreen(hovered);
      const halfLabel = hoverLabel.offsetWidth / 2 + 6;
      const left = x / width * stage.clientWidth;
      const anchor = y / height * stage.clientHeight;
      const top = anchor + 12 + hoverLabel.offsetHeight > stage.clientHeight
        ? anchor - 12 - hoverLabel.offsetHeight : anchor + 12;
      hoverLabel.style.left = `${Math.max(halfLabel, Math.min(stage.clientWidth - halfLabel, left))}px`;
      hoverLabel.style.top = `${Math.max(4, Math.min(stage.clientHeight - hoverLabel.offsetHeight - 4, top))}px`;
    }
    canvas.style.touchAction = navigation.canPanTouch ? "none" : "pan-y";
    selectionLabel.hidden = !selected || Boolean(hovered);
    if (!selectionLabel.hidden) {
      const [px, py] = pointOnScreen(selected);
      selectionLabel.hidden = px < 0 || py < 0 || px > width || py > height;
      selectionLabel.textContent = selected.entry.name.split(".").at(-1);
      const half = selectionLabel.offsetWidth / 2;
      selectionLabel.style.left = Math.max(half, Math.min(stage.clientWidth - half, px / width * stage.clientWidth)) + "px";
      selectionLabel.style.top = Math.max(0, py / height * stage.clientHeight - selectionLabel.offsetHeight - 14) + "px";
    }
    placeLabels(frame);
    const visibleBundles = frame.bundles;
    showConnectionCounts(visibleBundles);
    if (!ctx) return;
    ctx.setTransform(2, 0, 0, 2, 0, 0);
    ctx.clearRect(0, 0, width, height);
    if (visibleBundles.length) {
      ctx.strokeStyle = "rgba(170, 199, 188, .33)";
      ctx.lineCap = "round";
      for (const { a, b, ab, ba } of visibleBundles) {
        ctx.strokeStyle = !highlighted ? "rgba(170, 199, 188, .33)"
          : a === highlighted || b === highlighted ? "#a6e2cb" : "rgba(170, 199, 188, .09)";
        const angle = Math.atan2(b.y - a.y, b.x - a.x);
        const dx = Math.cos(angle);
        const dy = Math.sin(angle);
        ctx.lineWidth = 1 + Math.log10(ab + ba + 1) * 2;
        ctx.beginPath();
        const gap = 6 / view.zoom;
        ctx.moveTo(...screen(a.x + dx * (a.radius + gap), a.y + dy * (a.radius + gap)));
        ctx.lineTo(...screen(b.x - dx * (b.radius + gap), b.y - dy * (b.radius + gap)));
        ctx.stroke();
      }
      ctx.lineCap = "butt";
      ctx.lineWidth = 1;
    }
    for (const region of frame.labels) {
      ctx.strokeStyle = "#42605a";
      ctx.beginPath();
      ctx.arc(...screen(region.x, region.y), region.radius * view.zoom + 5, 0, 2 * Math.PI);
      // Clear crossing bundles under unrelated clusters before drawing their dots.
      ctx.globalCompositeOperation = "destination-out";
      ctx.fillStyle = "#000";
      ctx.fill();
      ctx.globalCompositeOperation = "source-over";
      ctx.stroke();
    }
    const nearby = new Set();
    if (selected) {
      for (const [names, incoming, color] of [
        [selected.entry.dependencies, false, "#8dceb1"],
        [selected.entry.dependents, true, "#90bed2"],
      ]) {
        for (const name of names ?? []) {
          const point = scene.point(name);
          if (!point || point === selected) continue;
          nearby.add(point);
          line(incoming ? point : selected, incoming ? selected : point, color);
        }
      }
    }
    for (const [, color] of categories) {
      ctx.fillStyle = color;
      ctx.beginPath();
      for (const point of frame.points) {
        if (colors.get(point.entry) !== color || (selected && point === selected)) continue;
        const [x, y] = pointOnScreen(point);
        if (x < -8 || x > width + 8 || y < -8 || y > height + 8) continue;
        const r = nearby.has(point) ? 4 : Math.min(3, 1.35 + view.zoom * .15);
        if (color === MAP_NODE_COLORS.green) ctx.rect(x - r, y - r, r * 2, r * 2);
        else if (color === MAP_NODE_COLORS.blue) {
          ctx.moveTo(x + r, y);
          ctx.arc(x, y, r, 0, 2 * Math.PI);
        } else {
          ctx.moveTo(x, y - r);
          ctx.lineTo(x + r, y + r);
          ctx.lineTo(x - r, y + r);
          ctx.closePath();
        }
      }
      ctx.globalAlpha = selected ? .28 : .92;
      ctx.fill();
    }
    ctx.globalAlpha = 1;
    if (selected) {
      ctx.globalAlpha = 1;
      for (const point of nearby) {
        ctx.fillStyle = selected.entry.dependencies?.includes(point.entry.name) ? "#8dceb1" : "#90bed2";
        ctx.beginPath();
        ctx.arc(...pointOnScreen(point), 4, 0, 2 * Math.PI);
        ctx.fill();
      }
      ctx.strokeStyle = "#ffffff";
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.arc(...pointOnScreen(selected), 10, 0, 2 * Math.PI);
      ctx.stroke();
      ctx.lineWidth = 1;
      ctx.fillStyle = "#ffffff";
      ctx.beginPath();
      ctx.arc(...pointOnScreen(selected), 5, 0, 2 * Math.PI);
      ctx.fill();
    }
    if (hovered) {
      ctx.strokeStyle = "#edf5ee";
      ctx.beginPath();
      ctx.arc(...pointOnScreen(hovered), 7, 0, 2 * Math.PI);
      ctx.stroke();
    }
  }

  function populatePicker() {
    if (pickerPopulated || !picker.open) return;
    const candidates = [...(navigation.active?.points ?? scene.points)]
      .sort((a, b) => a.entry.name.localeCompare(b.entry.name));
    select.disabled = candidates.length === 0;
    const placeholder = element("option", "", candidates.length ? "Choose a declaration" : "No matching declarations");
    placeholder.value = "";
    placeholder.disabled = true;
    const options = document.createDocumentFragment();
    options.append(placeholder);
    for (const { entry } of candidates) {
      const option = element("option", "", entry.name);
      option.value = entry.name;
      options.append(option);
    }
    select.replaceChildren(options);
    pickerPopulated = true;
    select.value = navigation.selected?.entry.name ?? "";
  }

  function resetPicker(region) {
    pickerPopulated = false;
    caption.textContent = `Choose a declaration in ${region?.name ?? rootName}`;
    select.replaceChildren();
    populatePicker();
  }

  picker.addEventListener("toggle", () => {
    if (picker.open) populatePicker();
    else {
      select.replaceChildren();
      pickerPopulated = false;
    }
  });

  function updateRegion(previous) {
    const region = navigation.active;
    if (previous === region && !emptyModule) return;
    emptyModule = null;
    highlighted = null;
    regionHint.hidden = true;
    heading.textContent = region?.name ?? rootName;
    showDeclarationCount(region?.module.visibleCounts ?? hierarchy.root.visibleCounts);
    onRegionChange?.(region?.moduleName ?? null, browseMap);
    parentControl.disabled = !region;
    const backLabel = region?.parent ? "Back to parent region" :
      onReturnToOverview ? "Back to module overview" : "Back to whole map";
    parentControl.setAttribute("aria-label", backLabel);
    parentControl.title = region ? backLabel : "Already at the whole map";
    if (!aggregate) resetPicker(region);
    const single = Boolean(region && region.points.length === 1 && !region.children.length);
    setCompact(single || empty);
  }

  function setCompact(compact) {
    section.classList.toggle("is-compact", compact);
    for (const node of [stage, legend, preview, picker]) node.hidden = compact;
  }

  function publishSelection(push = true, previousView) {
    onMapStateChange?.({
      push, previousView,
      moduleName: navigation.active?.moduleName ?? null,
      selectedName: navigation.selected?.entry.name ?? null,
    });
  }

  function reset(animate = canAnimateCamera()) {
    hovered = null;
    const previous = navigation.active;
    navigation.reset(animate);
    animateCamera();
    updateRegion(previous);
    clearSelection();
    draw();
  }

  function returnToWholeMap() {
    if (onReturnToOverview) { onReturnToOverview(); return; }
    reset();
    publishSelection();
  }

  function browseMap(moduleName) {
    if (moduleName === rootName) {
      returnToWholeMap();
      return;
    }
    const region = scene.region(moduleName);
    if (region) openRegion(region);
    else returnToWholeMap();
  }

  function clearSelection() {
    if (stage.hidden && navigation.active) {
      openPoint(navigation.active.points[0]);
      return;
    }
    detail.hidden = true;
    if (pickerPopulated) select.value = "";
    preview.textContent = scene.frame(navigation).labels.length ? hint : "Select a dot or choose a declaration.";
    if (empty) {
      preview.hidden = false;
      preview.textContent = "No matching declarations. Change the filters above.";
    }
  }

  function openRegion(region, initial = false) {
    if (aggregate) {
      stopCamera();
      const transition = beginModuleTransition(marks.get(region));
      preview.setAttribute("role", "status");
      preview.setAttribute("aria-live", "polite");
      preview.textContent = "Loading " + region.name + "…";
      onOpenModule(region.moduleName, transition);
      return;
    }
    if (!region.points.length) return;
    hovered = null;
    const previous = navigation.active;
    const previousView = { width, ...navigation.view };
    navigation.open(region, !initial && canAnimateCamera());
    updateRegion(previous);
    clearSelection();
    animateCamera();
    draw();
    if (!initial) (stage.hidden ? parentControl : canvas).focus({ preventScroll: true });
    if (!initial) publishSelection(true, previousView);
  }

  function relation(title, names) {
    const block = element("ul", "research-map-relations");
    const { entries, availableCount } = declarationRelations(names, (name) => Boolean(scene.point(name)));
    const count = availableCount === entries.length ? String(entries.length) : `${entries.length} total, ${availableCount} on map`;
    const summary = element("summary", "", `${title} (${count})`);
    const list = element("details", "research-map-relation");
    list.open = availableCount > 0 && availableCount <= 5;
    list.append(summary, block);
    for (const { name, available } of entries) {
      if (!available) continue;
      const item = element("li", "");
      const link = button(name.split(".").at(-1), () => openPoint(scene.point(name), true), "research-map-related");
      link.title = name;
      link.setAttribute("aria-label", `Show ${name} on the map`);
      const namespace = element("small", "", name.split(".").slice(0, -1).join("."));
      if (namespace.textContent) link.append(namespace);
      item.append(link);
      block.append(item);
    }
    if (entries.length && !availableCount) list.append(element("p", "muted", "No related declarations match this map."));
    return list;
  }

  function openPoint(point, focusDetail = false) {
    if (!point) return;
    hovered = null;
    const previous = navigation.active;
    const previousView = { width, ...navigation.view };
    navigation.select(point);
    animateCamera();
    updateRegion(previous);
    if (pickerPopulated) select.value = point.entry.name;
    const head = element("header", "research-map-detail-header");
    const { name, kind } = point.entry;
    const parts = name.split(".");
    const shortName = parts.pop();
    const title = identifier("h3", "research-map-detail-title", shortName);
    title.title = name;
    title.setAttribute("aria-label", name);
    title.tabIndex = -1;
    const graph = button("View dependency graph", () => onOpenDeclaration(point.entry.name, { fromMap: true }),
      "focus-button research-map-open-graph");
    head.append(title);
    const meta = element("div", "research-map-meta");
    meta.append(identifier("small", "", [kind, parts.join(".")].filter(Boolean).join(" · ")));
    const actions = element("div", "declaration-detail-actions");
    actions.append(graph);
    appendRoadmapLinks(actions, name, catalog, Boolean(onReturnToOverview));
    const source = declarationSourceLink(point.entry);
    if (source) meta.append(source);
    detail.replaceChildren(sheetHeader(detail, "Declaration", closeDetail), head, ...declarationStatement(point.entry), meta, actions,
      relation("Depends on", point.entry.dependencies),
      relation("Used by", point.entry.dependents));
    detail.hidden = false;
    detail.scrollTop = 0;
    draw();
    if (focusDetail) {
      publishSelection(true, previousView);
      parentControl.setAttribute("aria-label", "Back to previous view");
      parentControl.title = "Back to previous view";
      title.focus?.({ preventScroll: true });
      if (narrowMap() && !stage.hidden) stage.scrollIntoView?.({ block: "start" });
      else frame.workspace.scrollIntoView?.({ block: "nearest" });
    }
  }

  function zoomBy(factor, x, y) {
    const previous = navigation.active;
    if (!navigation.zoom(factor, x, y, canAnimateCamera())) return;
    hovered = null;
    if (previous && !navigation.active && onReturnToOverview) return onReturnToOverview();
    updateRegion(previous);
    if (navigation.active !== previous) {
      clearSelection();
      publishSelection();
    }
    animateCamera();
    draw();
  }

  function coords(event) {
    const rect = canvas.getBoundingClientRect();
    return [(event.clientX - rect.left) * width / rect.width, (event.clientY - rect.top) * height / rect.height];
  }

  bindPinchZoom(stage, () => {
    drag = null;
    canvas.classList.remove("is-dragging");
  }, (factor, clientX, clientY) => zoomBy(factor, ...coords({ clientX, clientY })));

  let touch = false;
  let tapStart;
  canvas.addEventListener("pointerdown", (event) => {
    touch = event.pointerType === "touch";
    if (!event.isPrimary || event.button !== 0) return;
    drag = null;
    tapStart = touch ? coords(event) : null;
    if (touch && !navigation.canPanTouch) return;
    stopCamera();
    canvas.style.cursor = "";
    if (hovered) {
      hovered = null;
      draw();
    }
    drag = { id: event.pointerId, start: coords(event), view: { ...navigation.view }, moved: false };
    canvas.setPointerCapture(event.pointerId);
  });
  canvas.addEventListener("pointermove", (event) => {
    const [x, y] = coords(event);
    if (drag?.id === event.pointerId) {
      const dx = x - drag.start[0];
      const dy = y - drag.start[1];
      if (!drag.moved) {
        const rect = canvas.getBoundingClientRect();
        if (touch ? Math.hypot(dx * rect.width / width, dy * rect.height / height) < 10
          : Math.hypot(dx, dy) < 7) return;
      }
      if (!drag.moved) canvas.classList.add("is-dragging");
      drag.moved = true;
      navigation.pan(-dx, -dy, drag.view);
      draw();
    } else if (event.pointerType !== "touch" && !camera.running) {
      const target = scene.frame(navigation).target(x, y);
      highlightRegion(target.region);
      if (aggregate) {
        canvas.style.cursor = target.region ? "pointer" : "";
        return;
      }
      const point = target.point ?? null;
      if (!point && hovered && !hoverLabel.hidden) {
        const box = hoverLabel.getBoundingClientRect();
        if (event.clientX >= box.left && event.clientX <= box.right &&
            event.clientY >= box.top - 12 && event.clientY <= box.bottom + 12) return;
      }
      if (point !== hovered) {
        hovered = point;
        draw();
      }
    }
  });
  stage.addEventListener("pointerleave", (event) => {
    highlightRegion(null);
    if (!hovered || event.pointerType === "touch" || document.activeElement === hoverLabel) return;
    hovered = null;
    draw();
  });
  for (const type of ["pointerup", "pointercancel", "lostpointercapture"]) {
    canvas.addEventListener(type, (event) => {
      if (type === "pointercancel") tapStart = null;
      if (drag?.id !== event.pointerId) return;
      canvas.classList.remove("is-dragging");
      if (type === "pointercancel") drag = null;
    });
  }
  canvas.addEventListener("click", (event) => {
    if (drag?.moved) { drag = null; return; }
    drag = null;
    const finger = event.pointerType === "touch" || touch;
    const [x, y] = (finger && tapStart) || coords(event);
    tapStart = null;
    const frame = scene.frame(navigation);
    if (!aggregate && finger) {
      const rect = canvas.getBoundingClientRect();
      const hit = frame.touchTarget(x, y, rect.width / width, rect.height / height);
      if (hit.point) return openPoint(hit.point, true);
      if (hit.choices.length) {
        if (!navigation.canPanTouch) {
          navigation.magnify(x, y, 2.5, canAnimateCamera());
          animateCamera();
        }
        return showChoices(hit.choices, y, hit.region);
      }
      hovered = null;
      draw();
      if (hit.region) openRegion(hit.region);
      return;
    }
    const target = frame.target(x, y);
    if (target.region) openRegion(target.region);
    else if (target.point) openPoint(target.point, true);
  });
  canvas.addEventListener("wheel", (event) => {
    const factor = zoomFactorForWheel(event);
    if (!factor) return;
    event.preventDefault();
    zoomBy(factor, ...coords(event));
  }, { passive: false });
  canvas.addEventListener("keydown", (event) => {
    if (event.defaultPrevented) return;
    if (event.key === "Enter" && hovered) {
      event.preventDefault();
      openPoint(hovered, true);
      return;
    }
    if (event.key === "[" || event.key === "]") {
      event.preventDefault();
      const points = scene.frame(navigation).points.filter(point => {
        const [x, y] = pointOnScreen(point);
        return x >= 0 && x <= width && y >= 0 && y <= height;
      });
      if (!points.length) return;
      const step = event.key === "]" ? 1 : -1;
      const index = hovered ? points.indexOf(hovered) : step > 0 ? -1 : 0;
      hovered = points[(index + step + points.length) % points.length];
      draw();
      return;
    }
    const shift = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[event.key];
    if (shift) {
      stopCamera();
      hovered = null;
      navigation.pan(shift[0] * 70, shift[1] * 70);
      draw();
    } else if (event.key === "0" || event.key === "Escape") {
      returnToWholeMap();
    }
    else {
      const factor = zoomFactorForKey(event.key);
      if (!factor) return;
      zoomBy(factor);
    }
    event.preventDefault();
  });
  select.addEventListener("change", () => openPoint(scene.point(select.value), true));
  actions.home = returnToWholeMap;
  home.title = onReturnToOverview ? "Module overview" : "Whole map";
  home.setAttribute("aria-label", home.title);
  stage.append(canvas, hoverLabel, choices, selectionLabel, guide, regionHint);
  for (const event of ["pointerdown", "wheel", "keydown"]) stage.addEventListener(event, dismissGuide, true);
  surface.replaceChildren(stage);
  frame.path.replaceChildren();
  frame.detail?.remove();
  frame.detail = aggregate ? null : detail;
  legend.hidden = false;
  footer.replaceChildren(preview);
  if (!aggregate) {
    const overviewFooter = element("div", "research-map-overview");
    frame.path.append(breadcrumb);
    overviewFooter.append(overviewHeader);
    frame.workspace.append(detail);
    footer.append(picker, connectionDetails, overviewFooter);
  }
  const initialRegion = initialModule && scene.region(initialModule);
  if (initialRegion) openRegion(initialRegion, true);
  else {
    updateRegion(undefined);
    reset(false);
    if (initialModule && initialModule !== rootName) {
      emptyModule = initialModule.replace(/^LeanCondensedMatter\./, "");
      setCompact(true);
      heading.textContent = emptyModule.split(".").at(-1);
      showDeclarationCount({ definitions: 0, proved: 0, missingAxiomData: 0 });
      onRegionChange(emptyModule, browseMap);
      parentControl.disabled = false;
      parentControl.title = "Back to parent region";
      parentControl.setAttribute("aria-label", parentControl.title);
      preview.hidden = false;
      preview.textContent = "No visible declarations here. Change the filters or explore a parent module.";
    }
  }
  if (selectedName && selectedName !== navigation.selected?.entry.name) openPoint(scene.point(selectedName));
  let resizeObserver;
  function resize() {
    const { clientWidth, clientHeight } = stage;
    const nextWidth = clientHeight ? Math.round(height * clientWidth / clientHeight) : width;
    if (nextWidth > 0 && Math.abs(nextWidth - width) > 2) {
      highlightRegion(null);
      const moduleName = navigation.active?.moduleName;
      const name = navigation.selected?.entry.name;
      stopCamera();
      hovered = null;
      drag = null;
      width = nextWidth;
      if (ctx) canvas.width = width * 2;
      scene = createMapScene(hierarchy, width, height);
      navigation = createMapNavigation(width, height);
      const region = moduleName && scene.region(moduleName);
      const point = name && scene.point(name);
      if (region) navigation.open(region, false);
      if (point) navigation.select(point);
      for (const label of labels.values()) label.remove();
      for (const mark of marks.values()) mark.remove();
      marks.clear();
      labels.clear();
    }
    draw();
  }
  return {
    frame,
    element: section,
    currentView: () => ({ width, ...navigation.view,
      moduleName: stage.hidden || navigation.selected ? null : navigation.active?.moduleName }),
    mount(previous, outgoingCanvas) {
      document.addEventListener("keydown", dismissPreview, true);
      try {
        guide.hidden = !aggregate || window.localStorage?.getItem("explorer.zoomGuideSeen") === "1";
        guide.textContent = window.matchMedia?.("(pointer: coarse)").matches
          ? "Pinch to zoom" : "Ctrl / ⌘ + scroll to zoom";
      } catch {}
      resize();
      const saved = window.history?.state?.previousView;
      if (saved && saved.width === width) {
        navigation.restoreView(saved);
        draw();
      }
      if (previous?.moduleName && !stage.hidden && canAnimateCamera()) {
        if (aggregate) {
          const field = previous.moduleName.split(".")[0];
          const region = scene.frame(navigation).labels.find(item => item.module.name === field);
          returnToModuleDisk(outgoingCanvas, canvas, marks.get(region));
        } else {
          const parent = navigation.active;
          const child = scene.region(previous.moduleName);
          if (child && parent && !navigation.selected && previous.moduleName.startsWith(parent.moduleName + ".")) {
            const destination = navigation.view;
            navigation.open(child, false);
            if (previous.width === width) navigation.restoreView(previous);
            navigation.open(parent, true, true, destination);
            draw();
            animateCamera();
          }
        }
      }
      if (window.history?.state?.mapBack && !aggregate) {
        parentControl.title = "Back to previous view";
        parentControl.setAttribute("aria-label", parentControl.title);
      }
      if (typeof ResizeObserver === "function") {
        resizeObserver = new ResizeObserver(resize);
        resizeObserver.observe(stage);
      } else window.addEventListener?.("resize", resize);
    },
    dispose() {
      clearTimeout(previewTimer);
      document.removeEventListener("keydown", dismissPreview, true);
      stopCamera();
      resizeObserver?.disconnect();
      window.removeEventListener?.("resize", resize);
    },
  };
}
