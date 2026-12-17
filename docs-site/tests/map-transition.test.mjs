import test from "node:test";
import assert from "node:assert/strict";
import { beginModuleTransition, moduleTransform, returnToModuleDisk } from "../map-transition.js";

test("zoom starts at the selected disk relative to the incoming canvas", () => {
  const box = { left: 20, top: 50, width: 400, height: 300 };
  const disk = { left: 70, top: 175, width: 50, height: 50 };
  assert.deepEqual(moduleTransform(disk, box), { x: -125, y: 0, scale: .1 });
});

test("reduced motion skips the transition before measuring the map", (t) => {
  globalThis.requestAnimationFrame = () => {};
  globalThis.window = { matchMedia: () => ({ matches: true }) };
  t.after(() => {
    delete globalThis.requestAnimationFrame;
    delete globalThis.window;
  });
  const mark = { animate() { assert.fail("Unexpected animation"); } };
  assert.equal(beginModuleTransition(mark), undefined);
});

test("loading a module does not move its disk before the incoming scene is ready", t => {
  globalThis.requestAnimationFrame = () => {};
  globalThis.window = { matchMedia: () => ({ matches: false }) };
  t.after(() => { delete globalThis.requestAnimationFrame; delete globalThis.window; });
  const mark = { animate() { assert.fail("Unexpected preliminary zoom"); },
    style: {}, getBoundingClientRect: () => ({ width: 50 }) };
  assert.equal(typeof beginModuleTransition(mark).capture(), "function");
});

test("return shrinks the outgoing scene to the selected disk and cleans up on input", t => {
  globalThis.requestAnimationFrame = () => {};
  globalThis.window = { matchMedia: () => ({ matches: false }) };
  t.after(() => { delete globalThis.requestAnimationFrame; delete globalThis.window; });
  const listeners = new Map();
  const stage = {
    append(node) { this.child = node; },
    addEventListener(type, fn) { listeners.set(type, fn); },
    removeEventListener(type) { listeners.delete(type); },
  };
  const outgoing = {
    style: {}, setAttribute() {}, remove() { stage.child = null; },
    animate(frames, timing) {
      assert.equal(timing.direction, "reverse");
      assert.equal(frames[0].transform, "translate(-125px, 0px) scale(0.1)");
      assert.equal(frames[1].transform, "translate(0px, 0px) scale(1)");
      return { cancel() { this.oncancel(); } };
    },
  };
  const canvas = { parentElement: stage, clientWidth: 400,
    getBoundingClientRect: () => ({ left: 20, top: 50, width: 400, height: 300 }) };
  const mark = { getBoundingClientRect: () => ({ left: 70, top: 175, width: 50, height: 50 }) };
  returnToModuleDisk(outgoing, canvas, mark);
  assert.equal(stage.child, outgoing);
  listeners.get("wheel")();
  assert.equal(stage.child, null);
  assert.equal(listeners.size, 0);
});
