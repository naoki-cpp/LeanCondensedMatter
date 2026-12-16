import { renderModuleSummary } from "../module-summary.js";
import { renderRoadmap } from "../roadmap.js";
import { test } from "node:test";
import assert from "node:assert/strict";
import { declarationAllowed, declarationCounts } from "../declaration-model.js";
import { createModuleOverview } from "../module-overview.js";
import { declarationRelations, declarationSourceLink, declarationStatement } from "../declaration-details.js";
import { createDeclarationVisibility } from "../declaration-visibility.js";

test("definition filter and generated declarations", () => {
  for (const kind of ["def", "abbrev", "opaque"]) {
    assert.equal(declarationAllowed({ kind }, "definition"), true);
  }
  assert.equal(declarationAllowed({ kind: "theorem" }, "definition"), false);
  assert.equal(declarationAllowed({ kind: "def", generated: true }), false);
  assert.equal(declarationAllowed({ kind: "def", generated: true }, "*", true), true);
  assert.deepEqual(declarationCounts([
    { kind: "def" }, { kind: "def" }, { kind: "theorem", generated: true },
  ]), { definitions: 2, theorems: 0, proved: 0, missingAxiomData: 0, total: 2, generated: 1 });
  assert.deepEqual(declarationCounts([
    { kind: "theorem" }, { kind: "theorem", axioms: [] }, { kind: "theorem", axioms: ["sorryAx"] },
  ]), { definitions: 0, theorems: 3, proved: 1, missingAxiomData: 1, total: 3, generated: 0 });
});

class Element {
  constructor(tag) {
    this.tag = tag;
    this.children = [];
    this.textContent = "";
    this.style = {};
    this.dataset = {};
    this.classList = { add() {}, toggle() {} };
  }
  focus() {}
  getContext() { return null; }
  append(...children) {
    for (const node of children) if (typeof node === "object") node.parent = this;
    this.children.push(...children);
  }
  remove() { this.parent.children = this.parent.children.filter(child => child !== this); }
  prepend(...children) { this.children.unshift(...children); }
  replaceChildren(...children) { this.children = children; }
  setAttribute(key, value) { this[key] = value; }
  getAttribute(key) { return this[key]; }
  addEventListener(event, callback) { this[event] = callback; }
  text() { return this.textContent + this.children.map((child) => child.text?.() ?? child).join(" "); }
  find(tag) { return this.children.flatMap((child) => typeof child === "object"
    ? [...(child.tag === tag ? [child] : []), ...child.find(tag)] : []); }
}

test("shared declaration detail counts distinct relations and keeps opaque bodies hidden", () => {
  globalThis.document = { createDocumentFragment: () => new Element("fragment"), createElement: (tag) => new Element(tag), createTextNode: (text) => text };
  const entry = { name: "example", sourceFile: "Example.lean", sourceLine: 1, sourceEndLine: 2, statement: "Nat" };
  assert.deepEqual(declarationRelations(["a", "b", "a"], (name) => name === "a"), {
    entries: [{ name: "a", available: true }, { name: "b", available: false }], availableCount: 1,
  });
  assert.equal(declarationStatement({ ...entry, kind: "opaque" }).length, 1);
  assert.equal(declarationStatement({ ...entry, kind: "def" }).at(-1).tag, "details");
  const structuredOnly = { kind: "def", statement: "Nat", structuredStatement: { definitionBody: { text: "1" } } };
  assert.equal(declarationStatement(structuredOnly).at(-1).tag, "details");
  assert.equal(declarationStatement({ ...structuredOnly, kind: "opaque" }).length, 1);
});

test("source links and cached definition bodies follow the catalog revision", async (t) => {
  globalThis.document = { createDocumentFragment: () => new Element("fragment"), createElement: (tag) => new Element(tag) };
  const requests = [];
  t.mock.method(globalThis, "fetch", async (url) => {
    requests.push(url);
    const body = requests.length;
    return { ok: true, text: async () => "def example := " + body };
  });
  const a = "a".repeat(40), b = "b".repeat(40);
  for (const [sourceCommit, body] of [[undefined, 1], [a, 2], [b, 3], [a, 2]]) {
    const entry = { kind: "def", statement: "Nat", sourceFile: "A B.lean",
      sourceLine: 1, sourceEndLine: 1, sourceCommit };
    assert.ok(declarationSourceLink(entry).href.endsWith("/blob/" + (sourceCommit ?? "main") + "/A%20B.lean#L1"));
    const disclosure = declarationStatement(entry).at(-1);
    disclosure.open = true;
    disclosure.children[1].isConnected = true;
    await disclosure.toggle();
    assert.equal(disclosure.find("pre")[0].textContent, String(body));
  }
  assert.deepEqual(requests.map((url) => url.split("/").slice(-2)),
    ["main", a, b].map((sha) => [sha, "A%20B.lean"]));
});

function togglePicker(overview, open = true) {
  const disclosure = overview.find("details").find(item => item.className === "research-map-picker");
  disclosure.open = open;
  disclosure.toggle();
  return disclosure.find("select")[0];
}

test("a phone tap near clustered theorems offers all nearby names before entering the module", async () => {
  globalThis.document = { createDocumentFragment: () => new Element("fragment"),
    createElement: tag => new Element(tag), createTextNode: text => text };
  globalThis.window = { devicePixelRatio: 1 };
  globalThis.fetch = async () => ({ ok: true, text: async () => "" });
  const catalog = Array.from({ length: 200 }, (_, i) => ({
    name: "Example.result_" + i, module: "LeanCondensedMatter.Example",
    kind: "theorem", generated: false, statement: "True", dependencies: [], dependents: [],
  }));
  const explorer = createModuleOverview({ catalog });
  const [root] = (await explorer.prepare("LeanCondensedMatter"))().nodes;
  const [canvas] = root.find("canvas");
  canvas.getBoundingClientRect = () => ({ left: 0, top: 0, width: 320, height: 224 });
  const tap = { clientX: 164, clientY: 99, pointerType: "touch", pointerId: 1, isPrimary: true, button: 0 };
  canvas.pointerdown(tap);
  canvas.click({ ...tap, clientX: 170 });
  const choices = root.find("div").find(item => item.className === "research-map-choices");
  assert.equal(choices.hidden, false);
  const options = choices.find("button").filter(item => item.text().startsWith("result_"));
  assert.ok(options.length > 12);
  options[12].click();
  assert.equal(choices.hidden, true);
  assert.ok(root.find("h3").some(title => title.title === "Example." + options[12].textContent));
  const detail = root.find("section").find(item => item.className === "research-map-detail");
  const toggle = detail.find("button").find(item => item.className === "map-sheet-handle");
  toggle.click();
  assert.equal(toggle.getAttribute("aria-expanded"), "true");
  toggle.click();
  assert.equal(toggle.getAttribute("aria-expanded"), "false");
  detail.find("button").find(item => item.className === "map-sheet-dismiss").click();
  assert.equal(detail.hidden, true);
});

test("MixedOrderData overview counts and opens both definitions", async () => {
  globalThis.document = { createDocumentFragment: () => new Element("fragment"), createElement: (tag) => new Element(tag), createTextNode: (text) => text };
  globalThis.window = { devicePixelRatio: 1 };
  globalThis.fetch = async () => ({ ok: true, text: async () => "/-! # Mixed order data -/" });
  const overview = new Element("div");
  const names = ["componentMixedPosition", "componentMixedPositionEquiv"];
  let opened;
  const explorer = createModuleOverview({
    catalog: names.map((name) => ({ name, module: "LeanCondensedMatter.MixedOrderData",
      kind: "def", generated: false, statement: "Nat", dependencies: [],
      dependents: name === names[1] ? [names[0]] : [] })),
    onOpenDeclaration(name) { opened = name; },
  });
  overview.replaceChildren(...(await explorer.prepare("MixedOrderData"))().nodes);
  assert.match(overview.text(), /Definitions 2/);
  assert.match(overview.text(), /Theorems 0/);
  assert.match(overview.text(), /Total 2/);
  assert.equal(overview.find("h2").find((heading) => heading.id === "research-map-title")?.text(), "Mixed Order Data");
  assert.equal(overview.find("canvas").length, 1);
  assert.doesNotMatch(overview.text(), /Direct submodules|Module details/);
  overview.replaceChildren(...(await explorer.prepare("LeanCondensedMatter"))().nodes);
  const mapTitle = overview.find("h2").find((heading) => heading.id === "research-map-title");
  assert.equal(mapTitle?.text(), "LeanCondensedMatter");
  const region = overview.find("button").find((button) => button.className === "research-map-region");
  assert.equal(region.text(), "Mixed Order Data");
  assert.equal(overview.find("p").find((item) => item.className === "research-map-declaration-count")?.text(), "2 definitions · 0 proved theorems");
  region.click();
  assert.equal(mapTitle?.text(), "Mixed Order Data");
  const back = overview.find("button").find((item) => item.text() === "↶");
  assert.equal(back.disabled, false);
  back.click();
  assert.equal(mapTitle?.text(), "LeanCondensedMatter");
  assert.equal(back.disabled, true);
  region.click();
  assert.equal(overview.find("canvas").length, 1);
  const canvas = overview.find("canvas")[0];
  const hover = overview.find("button").find((item) => item.className === "research-map-hover");
  canvas.getBoundingClientRect = () => ({ left: 0, top: 0, width: 320, height: 224 });
  canvas.setPointerCapture = () => {};
  const tap = { clientX: 174, clientY: 112, pointerType: "touch", pointerId: 2, isPrimary: true, button: 0 };
  canvas.pointerdown(tap);
  canvas.pointermove({ ...tap, clientX: 180 });
  canvas.click({ ...tap, clientX: 180 });
  assert.equal(hover.hidden, true);
  assert.ok(overview.find("h3").some(title => title.title === names[0]));
  canvas.getBoundingClientRect = () => ({ left: 0, top: 0, width: 960, height: 670 });
  canvas.pointermove({ clientX: 480, clientY: 335, pointerType: "mouse", pointerId: 1 });
  assert.equal(hover.hidden, false);
  assert.ok(hover.text().includes("def · " + names[0]));
  overview.find("div").find(item => item.className?.includes("research-map-stage")).pointerleave({ pointerType: "mouse" });
  assert.equal(hover.hidden, true);
  canvas.keydown({ key: "]", preventDefault() {} });
  assert.ok(hover.text().includes(names[0]));
  canvas.keydown({ key: "]", preventDefault() {} });
  assert.ok(hover.text().includes(names[1]));
  canvas.keydown({ key: "Enter", preventDefault() {} });
  assert.equal(overview.find("option").length, 0);
  const picker = togglePicker(overview);
  assert.equal(picker.value, names[1]);
  assert.equal(togglePicker(overview, false).find("option").length, 0);
  assert.equal(togglePicker(overview).value, names[1]);
  picker.value = names[0];
  picker.change();
  assert.match(overview.text(), /Depends on \(0\)/);
  overview.find("button").find((item) => item.text() === "View dependency graph").click();
  assert.equal(opened, names[0]);
  picker.value = names[1];
  picker.change();
  assert.match(overview.text(), /Used by \(1\)/);
  overview.find("button").find((item) => item.text() === names[0]).click();
  assert.equal(overview.find("h3").find((item) => item.className === "research-map-detail-title").title, names[0]);
  assert.match(overview.text(), /Definitions 2/);
  assert.match(overview.text(), /Theorems 0/);
  assert.match(overview.text(), /Total 2/);
  overview.replaceChildren(...(await explorer.prepare("LeanCondensedMatter", names[1]))().nodes);
  assert.equal(togglePicker(overview).value, names[1]);
  assert.equal(overview.find("h3").find((item) => item.className === "research-map-detail-title").title, names[1]);
});

test("map filters points and picker while preserving the total dependency count", async () => {
  globalThis.document = { createDocumentFragment: () => new Element("fragment"), createElement: (tag) => new Element(tag), createTextNode: (text) => text };
  globalThis.window = { devicePixelRatio: 1 };
  globalThis.fetch = async () => ({ ok: false });
  const overview = new Element("div");
  const module = "LeanCondensedMatter.Example";
  const catalog = [
    { name: "result", kind: "theorem", dependencies: ["definition", "generated"] },
    { name: "definition", kind: "def", dependencies: [] },
    { name: "generated", kind: "theorem", generated: true, axioms: ["sorryAx"], dependencies: [] },
  ].map((entry) => ({ module, statement: "Nat", dependents: [], ...entry }));
  let generated = false;
  const explorer = createModuleOverview({ catalog,
    visibleDeclarations: () => createDeclarationVisibility(catalog, "theorem", generated) });
  overview.replaceChildren(...(await explorer.prepare("LeanCondensedMatter"))().nodes);
  let picker = togglePicker(overview);
  assert.deepEqual(picker.find("option").map(({ value }) => value), ["", "result"]);
  assert.match(overview.text(), /Definitions 0.*Theorems 1.*Total 1/);
  picker.value = "result";
  picker.change();
  assert.match(overview.text(), /Depends on \(2 total, 0 on map\)/);
  overview.replaceChildren(...(await explorer.prepare("Example"))().nodes);
  assert.ok(overview.find("div").some(node => node.className?.includes("research-map-stage") && node.hidden));
  assert.equal(overview.find("option").length, 0);
  assert.equal(overview.find("h3").find(item => item.className === "research-map-detail-title").title, "result");
  const empty = createModuleOverview({ catalog, modules: ["LeanCondensedMatter.Empty"] });
  overview.replaceChildren(...(await empty.prepare("Empty"))().nodes);
  assert.match(overview.text(), /No visible declarations/);
  assert.ok(overview.find("div").some(node => node.className?.includes("research-map-stage") && node.hidden));
  generated = true;
  overview.replaceChildren(...(await explorer.prepare("LeanCondensedMatter"))().nodes);
  picker = togglePicker(overview);
  assert.deepEqual(picker.find("option").map(({ value }) => value), ["", "generated", "result"]);
  assert.match(overview.text(), /Theorems 2.*Total 2.*Generated 1/);
  assert.match(overview.text(), /0 definitions · 0 proved theorems · 1 theorem without axiom data/);
});

test("roadmap renders progress scopes, expands results and refreshes filters", () => {
  globalThis.document = { createElement: tag => new Element(tag), createElementNS: (_, tag) => new Element(tag) };
  const section = new Element("section");
  const targets = Array.from({ length: 6 }, (_, i) => ({
    id: "R" + i, title: "Goal " + i, tracks: [i ? "A" : "B"], areas: ["Math"],
    milestones: i ? [{ status: "idea" }] : [{ status: "proved", scope: "Finite only" }, { status: "idea", scope: "General case" }],
    details: { path: "docs/roadmaps/example.md#goal", label: "Details" },
  }));
  renderRoadmap(section, { tracks: { A: { name: "Alpha" }, B: { name: "Beta" } },
    statuses: { idea: "Planned", proved: "Done" }, targets });
  assert.equal(section.find("li").length, 5);
  section.find("button").find(item => item.textContent.startsWith("Show all")).click();
  assert.equal(section.find("li").length, 6);
  assert.equal(section.find("path").length, 7);
  const ring = section.find("a").find(node => node.getAttribute("class") === "ring-target");
  const preview = section.find("a").find(node => node.className === "preview-target");
  ring.pointerenter({ pointerType: "mouse" });
  assert.equal(preview.hidden, true);
  ring.pointerleave({ pointerType: "mouse" });
  ring.pointerdown({ pointerType: "touch" });
  let intercepted = false;
  ring.click({ preventDefault() { intercepted = true; } });
  assert.equal(intercepted, true);
  assert.equal(preview.hidden, false);
  assert.equal(preview.href, ring.getAttribute("href"));
  const field = section.find("button").find(item => item.textContent === "Math");
  field.click();
  assert.equal(field.getAttribute("aria-pressed"), "true");
  field.click();
  assert.equal(field.getAttribute("aria-pressed"), "false");
  const search = section.find("input")[0];
  search.value = "r4";
  search.input();
  assert.equal(section.find("li").length, 1);
  assert.match(section.text(), /Goal 4/);
  field.click();
  section.find("button").find(item => item.textContent === "6").click();
  assert.equal(search.value, "");
  assert.equal(field.getAttribute("aria-pressed"), "false");
  assert.match(section.text(), /5 of 6 targets/);
  const [track] = section.find("select");
  section.find("button").find(item => item.textContent === "Proved").click();
  assert.equal(section.find("li").length, 1);
  assert.match(section.text(), /Finite only.*General case/);
  assert.equal(section.find("a").find(node => node.className === "target-link").href, "?view=roadmap&target=R0");
  track.value = "A";
  track.change();
  assert.equal(section.find("li").length, 0);
});

test("roadmap appends near the last row and ignores obsolete filter callbacks", () => {
  globalThis.document = { createElement: tag => new Element(tag), createElementNS: (_, tag) => new Element(tag) };
  const section = new Element("section");
  let notify;
  section.ownerDocument = { defaultView: { IntersectionObserver: class {
    constructor(callback) { notify = callback; }
    observe(row) { assert.equal(row, section.find("li").at(-1)); }
    disconnect() {}
  } } };
  const targets = Array.from({ length: 54 }, (_, i) => ({
    id: "R" + i, title: "Goal " + i, tracks: [], areas: [], milestones: [], details: {},
  }));
  renderRoadmap(section, { tracks: {}, statuses: {}, targets });
  const first = section.find("li")[0];
  assert.equal(section.find("button").find(item => item.textContent.startsWith("Show all")).hidden, true);
  notify([{ isIntersecting: false }]);
  assert.equal(section.find("li").length, 5);
  notify([{ isIntersecting: true }]);
  assert.equal(section.find("li").length, 15);
  const stale = notify;
  const search = section.find("input")[0];
  search.value = "Goal 1";
  search.input();
  stale([{ isIntersecting: true }]);
  assert.equal(section.find("li").length, 5);
  notify([{ isIntersecting: true }]);
  assert.equal(section.find("li").length, 11);
  search.value = "";
  search.input();
  const row = section.find("li")[0];
  for (let i = 0; i < 5; i++) notify([{ isIntersecting: true }]);
  assert.equal(section.find("li").length, 54);
  assert.equal(section.find("li")[0], row);
});

test("the root uses the shared map slots and opens only the requested region", () => {
  globalThis.document = { createElement: tag => new Element(tag), createTextNode: text => text };
  globalThis.window = { devicePixelRatio: 1 };
  const opened = [];
  const groups = [{ module: "LeanCondensedMatter.QuantumTheory", counts: [
    { kind: "theorem", generated: false, total: 100000, proved: 99999, missingAxiomData: 1 },
  ] }];
  const options = { kind: "*", generated: false, onOpen: name => opened.push(name) };
  const { nodes: [root], frame } = renderModuleSummary(groups, options);
  assert.equal(root.find("canvas").length, 1);
  assert.equal(root.find("select").length, 0);
  assert.equal(root.find("i").filter(node => node.className === "research-map-share").length, 1);
  for (const slot of ["map-tabs-slot", "map-search-slot", "map-controls-slot"]) {
    assert.equal(root.find("div").filter(node => node.className === slot).length, 1);
  }
  assert.match(root.text(), /99,999 proved theorems/);
  assert.deepEqual(opened, []);
  root.find("button").find(button => button.className === "research-map-region").click();
  assert.deepEqual(opened, [groups[0].module]);
  const home = frame.home;
  assert.ok(!root.find("button").some(node => ["+", "−"].includes(node.text())));
  const search = root.find("div").find(node => node.className === "map-search-slot");
  const [empty] = renderModuleSummary(groups, { ...options, frame, kind: "definition" }).nodes;
  assert.equal(empty, root);
  assert.ok(empty.find("button").includes(home));
  assert.ok(empty.find("div").includes(search));
  assert.match(empty.text(), /No matching declarations/);
  assert.ok(empty.find("div").some(node => node.className?.includes("research-map-stage") && node.hidden));
});
