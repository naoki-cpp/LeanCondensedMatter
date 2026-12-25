import assert from "node:assert/strict";
import test from "node:test";
import { buildStatementModel, expressionToTex } from "../statement-model.js";

const variable = (name) => ({ kind: "var", id: name, name });
const constant = (name) => ({ kind: "const", name });
const literal = (text) => ({ kind: "text", text });
const app = (name, args, argumentType, resultType) => ({
  kind: "app", fn: constant(name), args, argumentType, resultType,
});

test("QWZ normalized Pauli coefficient shows a stacked fraction with its complete radicand", () => {
  // LCM.Models.QWZ: normalized_south_iff_corner_negative, reduced tree
  // for the x-coefficient on the left of the first equality.
  const prefix = "QuantumTheory.Models.QWZ.";
  const labels = new Map([[prefix + "coefficients", "coefficients"], [prefix + "energySq", "energySq"],
    ["InternalSpace.PauliAxis.x", "x"]]);
  const m = variable("m");
  const k = variable("k");
  const co = app(prefix + "coefficients", [m, k, constant("InternalSpace.PauliAxis.x")],
    "InternalSpace.PauliAxis", "Real");
  const energySq = app(prefix + "energySq", [m, k], "Prod", "Real");
  const radical = app("Real.sqrt", [energySq], "Real", "Real");
  const quotient = app("HDiv.hDiv", [co, radical], "Real", "Real");
  assert.equal(expressionToTex(quotient, labels),
    String.raw`\frac{\mathrm{coefficients}\left(\mathrm{m},\,\mathrm{k},\,\mathrm{x}\right)}{\sqrt{\mathrm{energySq}\left(\mathrm{m},\,\mathrm{k}\right)}}`);
});

test("complex and rational fractions retain both operand boundaries; integer division does not change", () => {
  const x = variable("x");
  const y = variable("y");
  const symbolicSum = app("HAdd.hAdd", [x, y], "Complex", "Complex");
  assert.equal(expressionToTex(app("HDiv.hDiv", [literal("2"), symbolicSum], "Complex", "Complex")),
    String.raw`\frac{2}{\left(\mathrm{x}\right) + \left(\mathrm{y}\right)}`);
  assert.equal(expressionToTex(app("HDiv.hDiv", [x, y], "Rat", "Rat")),
    String.raw`\frac{\mathrm{x}}{\mathrm{y}}`);
  for (const [argumentType, resultType] of [["Nat", "Nat"], ["Int", "Int"], ["Nat", "Real"], [undefined, undefined]]) {
    assert.equal(expressionToTex(app("HDiv.hDiv", [x, y], argumentType, resultType)),
      String.raw`\left(\mathrm{x}\right) / \left(\mathrm{y}\right)`);
  }
  assert.equal(expressionToTex(app("HDiv.hDiv", [x], "Real", "Real")),
    String.raw`\mathrm{HDiv.hDiv}\left(\mathrm{x}\right)`);
});

test("the QWZ Brillouin-cell assumption preserves member, half-open bounds and original Lean text", () => {
  // LCM.Models.QWZ: berryCurvature_lower_eq_northCurl_of_ne_M, binder hk.
  const upper = app("HMul.hMul", [literal("2"), constant("Real.pi")], "Real", "Real");
  const side = app("Set.Ico", [literal("0"), upper], "Real", "Set");
  const cell = app("SProd.sprod", [side, side], "Set", "Set");
  const membership = app("Membership.mem", [cell, variable("k")], "Prod", "");
  const original = "k ∈ Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ico 0 (2 * Real.pi)";
  const model = buildStatementModel({ version: 1, binders: [
    { id: "hk", name: "hk", role: "assumption", type: membership, typeText: original },
  ], conclusion: constant("True") });
  const interval = String.raw`\left[0, \left(2\right) \cdot \left(\mathrm{pi}\right)\right)`;
  assert.equal(model.assumptions[0].tex, String.raw`\mathrm{k}\in ` + interval + String.raw`\times ` + interval);
  assert.equal(model.assumptions[0].typeText, original);
});

test("sorted interval fences, typed product grouping and generic fallback retain their distinctions", () => {
  const a = variable("a");
  const b = variable("b");
  for (const [suffix, left, right] of [["Icc", "[", "]"], ["Ico", "[", ")"], ["Ioc", "(", "]"], ["Ioo", "(", ")"]]) {
    assert.equal(expressionToTex(app("Set." + suffix, [a, b], "Real", "Set")),
      String.raw`\left` + left + String.raw`\mathrm{a}, \mathrm{b}\right` + right);
  }
  assert.equal(expressionToTex(app("Set.uIcc", [a, b], "Real", "Set")),
    String.raw`\mathrm{Set.uIcc}\left(\mathrm{a},\,\mathrm{b}\right)`);
  const sets = (left, right) => app("SProd.sprod", [left, right], "Set", "Set");
  assert.equal(expressionToTex(sets(a, sets(b, variable("c")))),
    String.raw`\mathrm{a}\times \left(\mathrm{b}\times \mathrm{c}\right)`);
  assert.equal(expressionToTex(app("SProd.sprod", [a, b], "Unknown", "Unknown")),
    String.raw`\mathrm{SProd.sprod}\left(\mathrm{a},\,\mathrm{b}\right)`);
});

test("membership reverses the catalog slots and groups a proposition-valued element", () => {
  // LCM.Models.QWZ: zero_mem_spectrum_iff begins with zero, not its spectrum.
  const spectrum = app("spectrum", [constant("Complex"), variable("H")], "ContinuousLinearMap", "Set");
  assert.equal(expressionToTex(app("Membership.mem", [spectrum, literal("0")], "Complex", "")),
    String.raw`0\in \mathrm{spectrum}\left(\mathbb{C},\,\mathrm{H}\right)`);
  const result = app("Eq", [variable("x"), variable("y")], "Real", "");
  assert.equal(expressionToTex(app("Membership.mem", [variable("S"), result], "", "")),
    String.raw`\left(\left(\mathrm{x}\right) = \left(\mathrm{y}\right)\right)\in \mathrm{S}`);
});
