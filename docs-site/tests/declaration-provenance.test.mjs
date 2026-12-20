import { test } from "node:test";
import assert from "node:assert/strict";
import { declarationStatement } from "../declaration-details.js";

function mockDocument(context) {
  const previous = globalThis.document;
  context.after(() => { globalThis.document = previous; });
  globalThis.document = {
    createElement(tag) {
      return {
        tag, children: [], textContent: "", classList: { add() {} },
        append(...nodes) { this.children.push(...nodes); },
        replaceChildren(...nodes) { this.children = nodes; },
        setAttribute() {}, addEventListener(name, callback) { this[name] = callback; },
      };
    },
  };
}
const text = (node) => typeof node === "string" ? node :
  [node.textContent, ...node.children.map(text)].join(" ");

test("shared declaration detail separates kernel classes, local occurrences, and physical annotations", (context) => {
  mockDocument(context);
  const [statement, provenance] = declarationStatement({
    kind: "theorem", statement: "True",
    provenance: {
      kernelAxioms: {
        standardAxioms: ["propext"], projectAxioms: ["Project.ax"],
        externalAxioms: ["External.ax"], sorryAxioms: ["sorryAx"],
      },
      hypotheses: [
        { name: "hβ", index: 3, implicit: false, usedByType: true, usedByProof: true,
          physicalAnnotation: "Positive inverse temperature." },
        { name: "other", index: 5, implicit: true, usedByType: false, usedByProof: false },
        { name: "opaqueTail", index: 6, implicit: false, usedByType: false, usedByProof: null },
      ],
    },
  });
  assert.equal(statement.tag, "div");
  assert.equal(provenance.tag, "details");
  const rendered = text(provenance);
  assert.match(rendered, /Standard logical axioms\s+propext/);
  assert.match(rendered, /Project-owned axioms\s+Project\.ax/);
  assert.match(rendered, /Other imported axioms\s+External\.ax/);
  assert.match(rendered, /Unfinished proof dependencies\s+sorryAx/);
  const [kernel, hypotheses] = rendered.split("Local proposition hypotheses");
  assert.doesNotMatch(kernel, /hβ|Positive inverse temperature/);
  assert.match(hypotheses, /not whether a hypothesis is logically necessary/);
  assert.match(hypotheses, /hβ\s+\(binder 4\)\s+type: mentioned; stored proof: mentioned/);
  assert.match(hypotheses, /other\s+\(binder 6, implicit\)\s+type: not mentioned; stored proof: not mentioned/);
  assert.match(hypotheses, /opaqueTail.*stored proof: unknown \(binder not exposed\)/);
  assert.match(hypotheses, /Source-annotated physical hypothesis: Positive inverse temperature/);
  assert.equal(hypotheses.match(/Source-annotated physical hypothesis/g).length, 1);
});

test("missing old provenance is not presented as known-empty new provenance", (context) => {
  mockDocument(context);
  const [, old] = declarationStatement({ kind: "theorem", statement: "True", axioms: [] });
  assert.match(text(old), /Axiom classes are unavailable/);
  assert.doesNotMatch(text(old), /No recorded/);
  const [, current] = declarationStatement({ kind: "theorem", statement: "True",
    provenance: { kernelAxioms: {}, hypotheses: [] } });
  assert.match(text(current), /No recorded kernel axiom dependencies/);
  assert.match(text(current), /No local proposition hypotheses recorded/);
});

test("real telescope positions give anonymous typeclass binders readable labels", (context) => {
  mockDocument(context);
  const [, evidence] = declarationStatement({
    kind: "theorem", statement: "True",
    structuredStatement: { binders: [{}, { role: "instance", typeText: "FiniteDimensional ℂ H" }] },
    provenance: { kernelAxioms: {}, hypotheses: [
      { name: "inst._@.Module._hyg.1", index: 1, implicit: true, usedByType: true, usedByProof: null },
    ] },
  });
  assert.match(text(evidence), /Typeclass assumption\s+\(binder 2, implicit\)\s+FiniteDimensional ℂ H/);
  assert.doesNotMatch(text(evidence), /_hyg/);
});

test("semantic review identifies candidate type and evidence and navigates project identity", (context) => {
  mockDocument(context);
  const selected = [];
  const [, review] = declarationStatement({
    kind: "theorem", statement: "True", retainedMention: true, reviewQueues: ["retainedReaudit"],
    reviewFindings: [
      { name: "Owner.general", scope: "project", relation: "definitional", evidence: "proofDependency" },
      { name: "External.general", scope: "mathlib", relation: "specialization", evidence: "boundedSearch" },
    ],
  }, { onReviewTarget: (name) => selected.push(name) });
  const display = text(review);
  assert.match(display, /Retained API: re-audit/);
  assert.match(display, /not an exact duplicate check or a recommendation to delete/);
  assert.match(display, /Owner\.general.*Definitionally equal statements.*Existing compiled proof dependency/);
  assert.match(display, /External\.general.*Proof by specialization.*Bounded candidate search; not a dependency/);
  assert.match(display, /Mathlib \(outside the project graph\)/);
  const descend = (node) => [node, ...node.children.flatMap(descend)];
  const buttons = descend(review).filter((node) => node.tag === "button");
  assert.equal(buttons.length, 1);
  buttons[0].click();
  assert.deepEqual(selected, ["Owner.general"]);
});

test("semantic review shows recorded rationale, even off the re-audit queue", (context) => {
  mockDocument(context);
  const [, review] = declarationStatement({ kind: "theorem", statement: "True",
    name: "Owner.retained", retainedMention: true, retainedRationale: "Independent `canonical` API." });
  assert.match(text(review), /Recorded retention rationale\s+Independent `canonical` API/);
  assert.doesNotMatch(text(review), /Retained API: re-audit/);
});

test("canonical consumer chains link later project declarations and bound the rendered list", (context) => {
  mockDocument(context);
  const calls = [];
  const [, review] = declarationStatement({
    kind: "theorem", statement: "True", name: "Root", reviewQueues: ["consumerChain"],
    singleConsumerChain: ["Root", ...Array.from({ length: 13 }, (_, i) => "Consumer" + i)],
  }, { onReviewTarget: (name) => calls.push(name) });
  const display = text(review);
  assert.match(display, /Compiled single-consumer chain/);
  assert.match(display, /only recorded compiled consumer/);
  assert.match(display, /\+ 2 more in the catalog/);
  assert.doesNotMatch(display, /Consumer12/);
  const descend = (node) => [node, ...node.children.flatMap(descend)];
  const buttons = descend(review).filter((node) => node.tag === "button");
  assert.equal(buttons.length, 11);
  buttons[0].click();
  assert.deepEqual(calls, ["Consumer0"]);
});
