import test from "node:test";
import assert from "node:assert/strict";

class Element {
  constructor(tagName, details) {
    this.tagName = tagName.toUpperCase();
    this.details = details;
  }
  attrs = new Map();
  classList = { add() {} };
  children = [];
  isConnected = true;
  overflow = 0;
  // A closed disclosure can still report the child's pre-layout width.
  get clientWidth() { return this.details.width; }
  get clientHeight() { return 24; }
  get scrollWidth() { return this.clientWidth + this.overflow; }
  get scrollHeight() { return this.clientHeight; }
  append(...children) { this.children.push(...children); }
  replaceChildren() {
    for (const child of this.children) child.isConnected = false;
    this.children = [];
  }
  setAttribute(name, value) { this.attrs.set(name, value); }
  removeAttribute(name) {
    this.attrs.delete(name);
    if (name === "tabindex") delete this.tabIndex;
  }
  querySelector(selector) {
    if (selector === "mjx-container") return this.missingOutput ? null : {};
    return this.failed ? {} : null;
  }
  closest(selector) {
    assert.equal(selector, "details:not([open])");
    return this.details.open ? null : this.details;
  }
}

const flush = () => new Promise((resolve) => setImmediate(resolve));

async function setup(t, typeFormula) {
  const original = { document: globalThis.document, window: globalThis.window };
  t.after(() => Object.assign(globalThis, original));
  const details = { tagName: "DETAILS", open: false, width: 310 };
  const container = new Element("div", details);
  details.querySelectorAll = () => container.children.filter((child) => child.className === "math-formula");
  let toggle;
  const widths = [];
  const cleared = [];
  globalThis.window = {
    MathJax: {
      async typesetPromise([formula]) {
        assert.equal(formula.textContent, "\\[x+1\\]");
        widths.push(formula.clientWidth);
        await typeFormula(formula, widths.length);
      },
      typesetClear: ([formula]) => cleared.push(formula),
    },
    setTimeout() {},
    addEventListener() {},
  };
  globalThis.document = {
    querySelector: () => ({}),
    createElement: (tag) => new Element(tag, details),
    addEventListener(name, handler, capture) {
      assert.equal(name, "toggle");
      assert.equal(capture, true);
      toggle = () => handler({ target: details });
    },
  };
  const { renderTexMath } = await import("../lean-math.js?" + encodeURIComponent(t.name));
  return { renderTexMath, details, container, widths, cleared, toggle };
}

test("a closed assumption waits for a measurable width and adjusts keyboard access on reflow", async (t) => {
  const { renderTexMath, details, container, widths, cleared, toggle } = await setup(t,
    (formula, count) => { formula.overflow = count === 1 ? 30 : 0; });
  renderTexMath(container, "x+1", "x + 1");
  await flush();
  const [formula, source] = container.children;
  assert.deepEqual(widths, []);
  assert.equal(source.children[1].textContent, "x + 1");
  details.open = true;
  toggle();
  await flush();
  assert.deepEqual(widths, [310]);
  assert.equal(formula.tabIndex, 0);
  assert.equal(formula.attrs.get("role"), "region");
  assert.equal(formula.attrs.get("aria-label"), "Scrollable mathematical formula");
  details.width = 450;
  toggle();
  await flush();
  assert.deepEqual(widths, [310, 450]);
  assert.deepEqual(cleared, [formula]);
  assert.equal(formula.tabIndex, undefined);
  assert.equal(formula.attrs.has("aria-label"), false);
});

test("a resolved MathJax parse error shows exact Lean, not an error formula", async (t) => {
  const { renderTexMath, details, container, widths, cleared } = await setup(t,
    (formula) => { formula.failed = true; });
  details.open = true;
  renderTexMath(container, "x+1", "  oldStatement x + 1\n", { includeSource: false });
  await flush();
  assert.deepEqual(widths, [310]);
  assert.equal(cleared.length, 1);
  assert.equal(container.children[0].className, "math-fallback-note");
  assert.equal(container.children[1].tagName, "PRE");
  assert.equal(container.children[1].textContent, "  oldStatement x + 1\n");
});

test("a stale typeset failure does not replace the currently mounted statement", async (t) => {
  let rejectTypeset;
  const { renderTexMath, details, container } = await setup(t,
    () => new Promise((_, reject) => { rejectTypeset = reject; }));
  details.open = true;
  renderTexMath(container, "x+1", "x + 1");
  await flush();
  container.replaceChildren();
  const replacement = new Element("code", details);
  container.append(replacement);
  rejectTypeset(new Error("Interrupted math"));
  await flush();
  assert.deepEqual(container.children, [replacement]);
});

test("a typeset that leaves only unprocessed TeX uses the same Lean fallback", async (t) => {
  const { renderTexMath, details, container } = await setup(t, (formula) => { formula.missingOutput = true; });
  details.open = true;
  renderTexMath(container, "x+1", "exact Lean");
  await flush();
  assert.equal(container.children[0].className, "math-fallback-note");
  assert.equal(container.children[1].textContent, "exact Lean");
});

