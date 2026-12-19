import { test } from "node:test";
import assert from "node:assert/strict";
import { actionButton, element, summaryChip, svg } from "../ui-elements.js";

test("shared controls preserve plain labels, button type and click handlers", (context) => {
  const listeners = new Map();
  const previous = globalThis.document;
  context.after(() => { globalThis.document = previous; });
  globalThis.document = {
    createElement: tag => ({ tag, textContent: "", className: "",
      addEventListener: (name, handler) => listeners.set(name, handler),
    }),
  };
  assert.deepEqual([element("wbr").className, element("wbr").textContent], ["", ""]);
  const chip = summaryChip("2 modules");
  assert.deepEqual([chip.tag, chip.className, chip.textContent], ["span", "summary-chip", "2 modules"]);
  let clicked = false;
  const button = actionButton("Trace <A>", () => { clicked = true; }, "focus-button");
  assert.deepEqual([button.type, button.className, button.textContent], ["button", "focus-button", "Trace <A>"]);
  listeners.get("click")();
  assert.equal(clicked, true);
});

test("graph and roadmap elements keep their SVG namespace and attributes", (context) => {
  const previous = globalThis.document;
  context.after(() => { globalThis.document = previous; });
  globalThis.document = {
    createElementNS: (ns, tag) => ({ ns, tag, values: new Map(),
      setAttribute(key, value) { this.values.set(key, value); },
    }),
  };
  const point = svg("circle", { cx: 3, r: 0, fill: "none" });
  assert.equal(point.ns, "http://www.w3.org/2000/svg");
  assert.deepEqual([...point.values.entries()], [["cx", "3"], ["r", "0"], ["fill", "none"]]);
  assert.equal(svg("g").values.size, 0);
});
