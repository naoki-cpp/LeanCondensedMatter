import { leanPrettyToTex } from "./lean-math.js";
import { argumentsOf, statementContext } from "./statement-types.js";
import { SYMBOLS, INFIX, identifier, styledVariable, applicationNotation, parenthesized,
  displayIndex, summationNotation, traceNotation, typedAtomNotation } from "./statement-notation.js";

// Full identifiers remain available in the symbol key. Colliding short names stay qualified.
function constantLabels(presentation) {
  const names = new Set();
  const variables = new Set(presentation.binders.map((binder) => binder.name));
  function visit(node, depth = 0) {
    if (!node || typeof node !== "object" || depth > 32) return;
    if (node.kind === "const" && typeof node.name === "string") names.add(node.name);
    if (node.kind === "var") variables.add(node.name);
    visit(node.fn, depth + 1);
    visit(node.binder?.type, depth + 1);
    visit(node.body, depth + 1);
    visit(node.traceTarget, depth + 1);
    visit(node.domain, depth + 1);
    visit(node.codomain, depth + 1);
    visit(node.valueType, depth + 1);
    for (const argument of argumentsOf(node)) visit(argument, depth + 1);
  }
  for (const binder of presentation.binders) visit(binder.type);
  visit(presentation.conclusion);
  visit(presentation.definitionBody);
  for (const field of presentation.fields ?? []) visit(field.type);
  const counts = new Map();
  for (const name of names) {
    const short = name.split(".").at(-1);
    counts.set(short, (counts.get(short) ?? 0) + 1);
  }
  return new Map([...names].map((name) => [name,
    counts.get(name.split(".").at(-1)) === 1 && !variables.has(name.split(".").at(-1)) ? name.split(".").at(-1) : name]));
}

// A lambda binder is identified by its elaborated free-variable ID, not its name.
// Synthetic names cannot capture Lean identifiers or enclosing synthetic binders.
function lambdaParts(node, depth, bound, render, prefix = "v") {
  if (node?.kind !== "lambda" || typeof node.binder?.id !== "string" ||
      !node.binder.type || !node.body || bound.has(node.binder.id) || depth > 32) return null;
  const index = displayIndex(depth, prefix);
  const type = render(node.binder.type);
  const scoped = new Map(bound);
  scoped.set(node.binder.id, index);
  const body = render(node.body, scoped);
  return type === null || body === null ? null : { index, type, body };
}

export function expressionToTex(node, labels = new Map(), depth = 0, bound = new Map(), roles = new Map()) {
  if (!node || depth > 32) return null;
  if (node.kind === "const") return SYMBOLS.get(node.name) ?? identifier(labels.get(node.name) ?? node.name);
  if (node.kind === "var") return bound.get(node.id) ?? styledVariable(node, roles);
  if (node.kind === "sort") return node.isProp ? "\\mathrm{Prop}" : "\\mathrm{Type}";
  // A pretty-printed fallback may mention a binder whose name was replaced.
  // Under a renamed binder, do not silently display such text as a free variable.
  if (node.kind === "text") return bound.size && !/^\d+(?:\.\d+)?$/u.test(node.text)
    ? null : typedAtomNotation(node, roles) ?? leanPrettyToTex(node.text);
  const render = (child, scope = bound) => expressionToTex(child, labels, depth + 1, scope, roles);
  const renderLambda = (lambda, prefix) => lambdaParts(lambda, depth, bound, render, prefix);
  if (node.kind === "arrow") {
    const domain = render(node.domain);
    const codomain = render(node.codomain);
    if (domain === null || codomain === null) return null;
    return (node.domain.kind === "arrow" ? parenthesized(domain) : domain) + "\\to " + codomain;
  }
  if (node.kind === "lambda") {
    const parts = renderLambda(node);
    return parts ? "\\lambda " + parts.index + "\\mathrel{:}" + parts.type + ".\\," + parts.body : null;
  }
  if (node.kind !== "app" || !Array.isArray(node.args)) return null;
  const sum = summationNotation(node, depth, render, (lambda) => renderLambda(lambda, "i"));
  if (sum !== null) return sum;
  const trace = traceNotation(node, render);
  if (trace !== null) return trace;
  const args = node.args.map((arg) => render(arg));
  if (args.some((arg) => arg === null)) return null;
  const notation = applicationNotation(node, args, roles, render);
  if (notation !== null) return notation;
  const fn = render(node.fn);
  if (fn === null) return null;
  const appliedFn = node.fn.kind === "lambda" ? parenthesized(fn) : fn;
  return args.length ? appliedFn + parenthesized(args.join(",\\,")) : fn;
}

export function buildStatementModel(presentation) {
  if (presentation?.version !== 1 || !Array.isArray(presentation.binders) || !presentation.conclusion ||
      presentation.binders.some((binder) => !binder || typeof binder.id !== "string" || !binder.type) ||
      (presentation.fields !== undefined && (!Array.isArray(presentation.fields) ||
        presentation.fields.some((field) => !field || typeof field.name !== "string" || !field.type)))) return null;
  const labels = constantLabels(presentation);
  const bindings = presentation.binders;
  const { covered, settings, roles } = statementContext(bindings);
  const render = (node) => expressionToTex(node, labels, 0, new Map(), roles);
  const row = (binder) => ({ ...binder, tex: render(binder.type) });
  return {
    settings,
    variables: bindings.filter((binder) => !covered.has(binder.id) && ["type", "variable"].includes(binder.role)).map(row),
    assumptions: bindings.filter((binder) => !covered.has(binder.id) && !["type", "variable"].includes(binder.role)).map(row),
    conclusion: { ...presentation.conclusion, tex: render(presentation.conclusion) },
    fields: (Array.isArray(presentation.fields) ? presentation.fields : []).map(row),
    definitionBody: typeof presentation.definitionBody?.text === "string"
      ? { text: presentation.definitionBody.text, tex: render(presentation.definitionBody) }
      : null,
    symbols: [...labels].filter(([name]) => !SYMBOLS.has(name) && !INFIX.has(name)),
  };
}
