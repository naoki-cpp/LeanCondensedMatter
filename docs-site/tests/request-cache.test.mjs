import { test } from "node:test";
import assert from "node:assert/strict";
import { cachedRequest } from "../request-cache.js";

test("an expired request cannot evict its replacement", async () => {
  const requests = new Map();
  let reject;
  const old = cachedRequest(requests, "module", () =>
    new Promise((_, fail) => { reject = fail; }));
  assert.equal(cachedRequest(requests, "module", () => assert.fail("duplicate load")), old);

  requests.delete("module");
  const fresh = cachedRequest(requests, "module", () => Promise.resolve("fresh"));
  reject(new Error("old"));
  await assert.rejects(old, /old/u);
  assert.equal(await fresh, "fresh");
  assert.equal(cachedRequest(requests, "module", () => assert.fail("evicted replacement")), fresh);
});
