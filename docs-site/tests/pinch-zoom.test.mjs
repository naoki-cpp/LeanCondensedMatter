import { test } from "node:test";
import assert from "node:assert/strict";
import { bindPinchZoom } from "../pinch-zoom.js";

test("pinching zooms around the midpoint, leaving one-finger scrolling and the next tap alone", () => {
  const handlers = {};
  const calls = [];
  let cancelled = 0;
  bindPinchZoom({ addEventListener(type, fn) { handlers[type] = fn; } },
    () => cancelled++, (...args) => calls.push(args));
  function send(type, ...xs) {
    let prevented = false;
    handlers[type]({ type, cancelable: true, touches: xs.map(clientX => ({ clientX, clientY: 30 })),
      preventDefault() { prevented = true; } });
    return prevented;
  }
  assert.equal(send("touchstart", 10), false);
  assert.equal(send("touchmove", 12), false);
  assert.equal(send("touchstart", 10, 30), true);
  send("touchmove", 10, 50);
  send("touchmove", 10, 30);
  send("touchend", 10);
  send("touchend");
  assert.equal(cancelled, 1);
  assert.deepEqual(calls, [[2, 30, 30], [.5, 20, 30]]);
  let blocked = 0;
  const click = { detail: 1, preventDefault() { blocked++; }, stopImmediatePropagation() {} };
  handlers.click(click);
  handlers.pointerdown();
  handlers.click(click);
  assert.equal(blocked, 1);
});
