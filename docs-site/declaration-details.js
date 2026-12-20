import { actionButton, element } from "./ui-elements.js";
import { renderLeanMath, renderLeanSourceFallback } from "./lean-math.js";
import { catalogData } from "./catalog-data.js";
import { renderStatement, renderStructuredDefinition } from "./statement-view.js";
import { loadRepositorySource, repositorySourcePath } from "./repository-source.js";

function sourceHref(entry) {
  if (!entry.sourceFile) return null;
  const line = entry.sourceLine ? `#L${entry.sourceLine}` : "";
  const path = repositorySourcePath(entry.sourceFile, entry.sourceCommit ?? "main");
  return `https://github.com/naoki-cpp/LeanCondensedMatter/blob/${path}${line}`;
}

function findDefinitionAssignment(source) {
  let blockCommentDepth = 0;
  let inString = false;
  let escaped = false;
  let nesting = 0;
  for (let index = 0; index < source.length; index += 1) {
    const pair = source.slice(index, index + 2);
    const character = source[index];

    if (blockCommentDepth > 0) {
      if (pair === "/-") {
        blockCommentDepth += 1;
        index += 1;
      } else if (pair === "-/") {
        blockCommentDepth -= 1;
        index += 1;
      }
      continue;
    }
    if (inString) {
      if (escaped) escaped = false;
      else if (character === "\\") escaped = true;
      else if (character === '"') inString = false;
      continue;
    }
    if (pair === "--") {
      const lineEnd = source.indexOf("\n", index + 2);
      if (lineEnd < 0) return -1;
      index = lineEnd;
      continue;
    }
    if (pair === "/-") {
      blockCommentDepth = 1;
      index += 1;
      continue;
    }
    if (character === '"') {
      inString = true;
      continue;
    }
    if (character === "(" || character === "[" || character === "{") nesting += 1;
    else if (character === ")" || character === "]" || character === "}") nesting = Math.max(0, nesting - 1);
    else if (nesting === 0 && pair === ":=") return index + 2;
  }
  return -1;
}

function extractDefinitionBody(source) {
  const assignmentEnd = findDefinitionAssignment(source);
  if (assignmentEnd < 0) return null;
  if (/^\s*\|/mu.test(source.slice(0, assignmentEnd))) return null;
  const body = source.slice(assignmentEnd).trim();
  return body || null;
}

function declarationSourceRange(entry, source) {
  const firstLine = entry.declarationStartLine ?? entry.sourceLine;
  const lastLine = entry.sourceEndLine ?? firstLine;
  if (!Number.isInteger(firstLine) || firstLine < 1 || !Number.isInteger(lastLine) || lastLine < firstLine) return null;
  const lines = source.split(/\r?\n/u);
  return lines.slice(firstLine - 1, lastLine).join("\n");
}

function definitionBody(entry) {
  if (entry.kind !== "def" && entry.kind !== "abbrev") return;
  const firstSourceLine = entry.declarationStartLine ?? entry.sourceLine;
  const hasStructuredBody = typeof entry.structuredStatement?.definitionBody?.text === "string";
  const hasSourceRange = entry.sourceFile && Number.isInteger(firstSourceLine) && Number.isInteger(entry.sourceEndLine);
  if (!hasStructuredBody && !hasSourceRange) return;

  const disclosure = element("details", "definition-body");
  const summary = element("summary", "", "Definition body");
  const content = element("div", "definition-body-content");
  content.setAttribute("aria-live", "polite");
  disclosure.append(summary, content);
  disclosure.addEventListener("toggle", async () => {
    if (!disclosure.open || disclosure.dataset.state === "loading" || disclosure.dataset.state === "loaded") return;
    disclosure.dataset.state = "loading";
    content.textContent = "Loading definition body…";
    try {
      content.replaceChildren();
      if (renderStructuredDefinition(content, entry)) {
        disclosure.dataset.state = "loaded";
        return;
      }
      if (!hasSourceRange) throw new Error("definition source range is unavailable");
      content.textContent = "Loading definition body…";
      const source = await loadRepositorySource(entry.sourceFile, entry.sourceCommit ?? "main");
      const sourceRange = declarationSourceRange(entry, source);
      if (!sourceRange) throw new Error("definition source range is unavailable");
      const body = extractDefinitionBody(sourceRange);
      if (!content.isConnected) return;
      disclosure.dataset.state = "loaded";
      content.replaceChildren();
      if (body) renderLeanMath(content, body);
      else renderLeanSourceFallback(content, sourceRange, "This definition uses Lean syntax that cannot be isolated as a formula.");
    } catch (error) {
      if (!content.isConnected) return;
      disclosure.dataset.state = "";
      content.replaceChildren(element("p", "error-message", "Definition source could not be loaded."));
      console.error(error);
    }
  });
  return disclosure;
}

export function declarationSourceLink(entry) {
  const href = sourceHref(entry);
  if (!href) return null;
  const link = element("a", "source-link", "View source");
  link.href = href;
  link.target = "_blank";
  link.rel = "noreferrer";
  return link;
}

const KERNEL_AXIOM_CLASSES = [
  ["standardAxioms", "Standard logical axioms"],
  ["projectAxioms", "Project-owned axioms"],
  ["externalAxioms", "Other imported axioms"],
  ["sorryAxioms", "Unfinished proof dependencies"],
];

function declarationProvenance(entry) {
  const evidence = entry.provenance;
  if (!evidence && !Array.isArray(entry.axioms)) return null;
  const disclosure = element("details", "lean-source declaration-provenance");
  disclosure.append(element("summary", "", "Compiled provenance"));
  const content = element("div", "provenance-content");
  disclosure.append(content);
  content.append(element("h4", "statement-section-title", "Kernel axiom dependencies"));
  const kernel = evidence?.kernelAxioms;
  const classified = kernel && typeof kernel === "object" && !Array.isArray(kernel) &&
    KERNEL_AXIOM_CLASSES.every(([key]) => !Object.hasOwn(kernel, key) ||
      (Array.isArray(kernel[key]) && kernel[key].every((name) => typeof name === "string")));
  const groups = classified ? KERNEL_AXIOM_CLASSES.filter(([key]) => kernel[key]?.length) : [];
  if (groups.length) {
    const classes = element("dl", "axiom-classes");
    for (const [key, label] of groups) {
      const names = element("dd");
      names.append(element("code", "", kernel[key].join(", ")));
      classes.append(element("dt", "", label), names);
    }
    content.append(classes);
  } else if (classified) {
    content.append(element("p", "muted", "No recorded kernel axiom dependencies."));
  } else if (Array.isArray(entry.axioms)) {
    content.append(element("p", "muted", "Axiom classes are unavailable for this catalog snapshot."));
    if (entry.axioms.length) content.append(element("code", "", entry.axioms.join(", ")));
  } else {
    content.append(element("p", "muted", "Kernel axiom dependency data is unavailable."));
  }

  if (!Array.isArray(evidence?.hypotheses) || evidence.hypotheses.some((entry) =>
    !entry || typeof entry.name !== "string" || !Number.isSafeInteger(entry.index) || entry.index < 0 ||
    typeof entry.implicit !== "boolean" || typeof entry.usedByType !== "boolean" ||
    (entry.usedByProof !== null && typeof entry.usedByProof !== "boolean") ||
    (entry.physicalAnnotation != null && typeof entry.physicalAnnotation !== "string"))) return disclosure;
  content.append(element("h4", "statement-section-title", "Local proposition hypotheses"));
  if (evidence.hypotheses.length === 0) {
    content.append(element("p", "muted", "No local proposition hypotheses recorded."));
    return disclosure;
  }
  content.append(element("p", "muted",
    "Occurrences describe compiled syntax, not whether a hypothesis is logically necessary."));
  const rows = element("ul", "hypothesis-occurrences");
  for (const hypothesis of evidence.hypotheses) {
    const row = element("li");
    const binder = entry.structuredStatement?.binders?.[hypothesis.index];
    const instance = binder?.role === "instance";
    row.append(element(instance ? "span" : "code", "", instance ? "Typeclass assumption" : hypothesis.name),
      " (binder " + (hypothesis.index + 1) + (hypothesis.implicit ? ", implicit)" : ")"));
    if (typeof binder?.typeText === "string") row.append(element("div", "hypothesis-type", binder.typeText));
    const type = hypothesis.usedByType ? "type: mentioned" : "type: not mentioned";
    const proof = hypothesis.usedByProof === null ? "stored proof: unknown (binder not exposed)" :
      hypothesis.usedByProof ? "stored proof: mentioned" : "stored proof: not mentioned";
    row.append(element("p", "muted", type + "; " + proof + "."));
    if (hypothesis.physicalAnnotation) {
      row.append(element("p", "physical-annotation", "Source-annotated physical hypothesis: " +
        hypothesis.physicalAnnotation));
    }
    rows.append(row);
  }
  content.append(rows);
  return disclosure;
}

const REVIEW_QUEUES = new Map([
  ["terminal", "Unresolved terminal theorem"],
  ["priorityTerminal", "Priority: no compiled consumer"],
  ["singleConsumer", "Unresolved single-consumer theorem"],
  ["publicSingleConsumer", "Public single-consumer helper candidate"],
  ["directWrapper", "Unresolved direct wrapper"],
  ["crossModuleWrapper", "Unresolved cross-module wrapper"],
  ["retainedReaudit", "Retained API: re-audit"],
  ["replacement", "Unresolved proof-replacement finding"],
  ["consumerChain", "Starts a compiled single-consumer chain"],
]);
const REVIEW_RELATIONS = new Map([
  ["definitional", "Definitionally equal statements"],
  ["specialization", "Proof by specialization"],
]);
const REVIEW_EVIDENCE = new Map([
  ["proofDependency", "Existing compiled proof dependency"],
  ["boundedSearch", "Bounded candidate search; not a dependency"],
]);

function declarationReview(entry, onReviewTarget) {
  const queues = Array.isArray(entry.reviewQueues)
    ? entry.reviewQueues.map((tag) => REVIEW_QUEUES.get(tag)).filter(Boolean) : [];
  const findings = Array.isArray(entry.reviewFindings) ? entry.reviewFindings.filter((finding) =>
    finding && typeof finding.name === "string" && REVIEW_RELATIONS.has(finding.relation) &&
    REVIEW_EVIDENCE.has(finding.evidence) && (finding.scope === "project" || finding.scope === "mathlib")) : [];
  const chain = Array.isArray(entry.singleConsumerChain) &&
    entry.singleConsumerChain.length > 2 && entry.singleConsumerChain[0] === entry.name &&
    entry.singleConsumerChain.every((name) => typeof name === "string") ? entry.singleConsumerChain : [];
  if (!entry.retainedMention && !queues.length && !findings.length && !chain.length) return null;
  const disclosure = element("details", "lean-source declaration-provenance");
  disclosure.append(element("summary", "", "Semantic review"));
  const content = element("div", "provenance-content");
  disclosure.append(content);
  content.append(element("p", "muted", "Advisory: not an exact duplicate check or a recommendation to delete an API."));
  if (entry.retainedMention) {
    content.append(element("p", "", "Retained API; still inspectable."));
    if (typeof entry.retainedRationale === "string" && entry.retainedRationale.trim()) {
      content.append(element("h4", "statement-section-title", "Recorded retention rationale"));
      content.append(element("p", "", entry.retainedRationale));
    }
  }
  if (entry.completedMention) content.append(element("p", "", "Recorded completed result."));
  if (queues.length) {
    const list = element("ul");
    for (const label of queues) list.append(element("li", "", label));
    content.append(list);
  }
  if (chain.length) {
    content.append(element("h4", "statement-section-title", "Compiled single-consumer chain"));
    content.append(element("p", "muted",
      "Each step is the preceding theorem’s only recorded compiled consumer."));
    const steps = element("ol", "hypothesis-occurrences");
    for (const name of chain.slice(0, 12)) {
      const step = element("li");
      step.append(name !== entry.name && onReviewTarget
        ? actionButton(name, () => onReviewTarget(name), "source-link")
        : element("code", "", name));
      steps.append(step);
    }
    content.append(steps);
    if (chain.length > 12) content.append(element("p", "muted", `+ ${chain.length - 12} more in the catalog`));
  }
  if (findings.length) {
    const list = element("ul", "hypothesis-occurrences");
    for (const finding of findings.slice(0, 20)) {
      const row = element("li");
      row.append(finding.scope === "project" && onReviewTarget
        ? actionButton(finding.name, () => onReviewTarget(finding.name), "source-link")
        : element("code", "", finding.name));
      const scope = finding.scope === "mathlib" ? "Mathlib (outside the project graph)" : "Project declaration";
      row.append(element("p", "muted", REVIEW_RELATIONS.get(finding.relation) + " · " +
        REVIEW_EVIDENCE.get(finding.evidence) + " · " + scope +
        (typeof finding.module === "string" ? " · " + finding.module : "")));
      list.append(row);
    }
    content.append(list);
    if (findings.length > 20) content.append(element("p", "muted", `+ ${findings.length - 20} more findings in the catalog`));
  }
  return disclosure;
}

export function declarationStatement(entry, { onReviewTarget } = {}) {
  function render(resolved) {
    const statement = element("div", "math-presentation");
    renderStatement(statement, resolved);
    const body = definitionBody(resolved);
    return [statement, body, declarationProvenance(resolved), declarationReview(resolved, onReviewTarget)].filter(Boolean);
  }
  if (!catalogData.hasDeferredStatement(entry)) return render(entry);

  // Both maps use this isolated container. A late response can update only its
  // original selection, never the details of a subsequently selected declaration.
  const container = element("div", "declaration-statement");
  container.setAttribute("aria-busy", "true");
  container.append(element("p", "muted", "Loading statement…"));
  catalogData.presentation(entry).then((presentation) => {
    let content;
    let structuredUnavailable = presentation.structuredUnavailable;
    try {
      content = render({ ...entry, ...presentation });
    } catch (error) {
      if (!presentation.structuredStatement) throw error;
      console.error(error);
      structuredUnavailable = true;
      content = render({ ...entry, ...presentation, structuredStatement: null });
    }
    if (structuredUnavailable) {
      content.unshift(element("p", "math-fallback-note",
        "Structured statement unavailable. Showing the original Lean statement."));
    }
    container.replaceChildren(...content);
  }).catch((error) => {
    console.error(error);
    const retry = element("button", "focus-button", "Retry statement");
    retry.type = "button";
    retry.addEventListener("click", () => container.replaceWith(...declarationStatement(entry, { onReviewTarget })));
    container.replaceChildren(element("p", "error-message",
      "Lean statement could not be loaded or displayed."), retry);
  }).finally(() => container.removeAttribute("aria-busy"));
  return [container];
}

export function declarationRelations(names, isAvailable) {
  const entries = [...new Set(names ?? [])].map((name) => ({ name, available: isAvailable(name) }));
  return { entries, availableCount: entries.filter((entry) => entry.available).length };
}
