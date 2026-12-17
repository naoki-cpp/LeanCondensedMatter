import test from "node:test";
import assert from "node:assert/strict";
import { searchCatalog } from "../catalog-search.js";

const entry = (name, module = "LeanCondensedMatter.Math", docString = "") => ({ name, module, docString });

test("search prioritizes identifier terms over modules and documentation before limiting", () => {
  const docs = entry("A", "Math", "apply exp");
  const module = entry("B", "Math.Exp.Apply");
  const qualified = entry("Exp.apply");
  const local = entry("NormedSpace.exp_apply_of_eigenvector");
  const entries = [docs, module, qualified, local];
  assert.deepEqual(searchCatalog(entries, " APPLY   exp ", 3), [local, qualified, module]);
  assert.deepEqual(searchCatalog(entries, "exp apply math", 10), [local, qualified, module, docs]);
  assert.deepEqual(searchCatalog(entries, "apply absent", 10), []);
  assert.deepEqual(searchCatalog(entries, " ", 10), []);
});

test("exact names and short names precede prefix matches", () => {
  const entries = ["Exp", "Math.Exp", "Exponential", "Math.Exponential"].map((name) => entry(name));
  assert.deepEqual(searchCatalog([...entries].reverse(), "exp", 4), entries);
});

test("module search supports separated terms without documentation", () => {
  const name = "LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.SourceCumulants";
  const item = { name, module: name };
  assert.deepEqual(searchCatalog([item], "ferm cumulants", 10), [item]);
  assert.deepEqual(searchCatalog([item], "ferm bos", 10), []);
});

test("public results win ties but exact private names remain searchable", () => {
  const hidden = entry("_private.Math.0.exp_apply");
  const visible = entry("Math.exp_apply");
  assert.deepEqual(searchCatalog([hidden, visible], "exp apply", 1), [visible]);
  assert.deepEqual(searchCatalog([hidden, visible], hidden.name, 1), [hidden]);
});
