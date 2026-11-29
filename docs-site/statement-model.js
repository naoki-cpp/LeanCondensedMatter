import { leanPrettyToTex } from "./lean-math.js";
import { head, argumentsOf, statementContext } from "./statement-types.js";
import { SYMBOLS, INFIX, COERCIONS, identifier, styledVariable, operatorNotation, parenthesized } from "./statement-notation.js";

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
function lambdaParts(node, labels, depth, bound, roles, prefix = "v") {
  if (node?.kind !== "lambda" || typeof node.binder?.id !== "string" ||
      !node.binder.type || !node.body || bound.has(node.binder.id) || depth > 32) return null;
  const index = "\\mathsf{" + prefix + "}_{" + depth + "}";
  const type = expressionToTex(node.binder.type, labels, depth + 1, bound, roles);
  const scoped = new Map(bound);
  scoped.set(node.binder.id, index);
  const body = expressionToTex(node.body, labels, depth + 1, scoped, roles);
  return type === null || body === null ? null : { index, type, body };
}

function binderNotation(node, labels, depth, bound, roles) {
  if (node.fn?.kind !== "const") return null;
  const name = node.fn.name;
  const finite = name === "Finset.sum" || name === "Finset.prod";
  if (!finite && name !== "tsum") return null;
  if (node.args.length !== (finite ? 2 : 1)) return null;
  const lambda = node.args[finite ? 1 : 0];
  const parts = lambdaParts(lambda, labels, depth, bound, roles, "i");
  if (!parts) return null;
  const domain = finite ? expressionToTex(node.args[0], labels, depth + 1, bound, roles) : parts.type;
  if (domain === null) return null;
  const op = name === "Finset.prod" ? "\\prod" : "\\sum";
  return op + "_{" + parts.index + "\\in " + domain +
    "}\\left(" + parts.body + "\\right)";
}

export function expressionToTex(node, labels = new Map(), depth = 0, bound = new Map(), roles = new Map()) {
  if (!node || depth > 32) return null;
  if (node.kind === "const") return SYMBOLS.get(node.name) ?? identifier(labels.get(node.name) ?? node.name);
  if (node.kind === "var") return bound.get(node.id) ?? styledVariable(node, roles);
  if (node.kind === "sort") return node.isProp ? "\\mathrm{Prop}" : "\\mathrm{Type}";
  // A pretty-printed fallback may mention a binder whose name was replaced.
  // Under a renamed binder, do not silently display such text as a free variable.
  if (node.kind === "text") return bound.size && !/^\d+(?:\.\d+)?$/u.test(node.text)
    ? null : leanPrettyToTex(node.text);
  if (node.kind === "lambda") {
    const parts = lambdaParts(node, labels, depth, bound, roles);
    return parts ? "\\lambda " + parts.index + "\\mathrel{:}" + parts.type + ".\\," + parts.body : null;
  }
  if (node.kind !== "app" || !Array.isArray(node.args)) return null;
  const binderTex = binderNotation(node, labels, depth, bound, roles);
  if (binderTex !== null) return binderTex;
  const args = node.args.map((arg) => expressionToTex(arg, labels, depth + 1, bound, roles));
  if (args.some((arg) => arg === null)) return null;
  const notation = operatorNotation(node, args, depth, roles,
    (operand) => expressionToTex(operand, labels, depth + 1, bound, roles));
  if (notation !== null) return notation;
  const name = head(node);
  if (INFIX.has(name) && args.length === 2) {
    return parenthesized(args[0]) + " " + INFIX.get(name) + " " + parenthesized(args[1]);
  }
  if (name === "Not" && args.length === 1) return "\\lnot\\left(" + args[0] + "\\right)";
  if (name === "HPow.hPow" && args.length === 2) return "\\left(" + args[0] + "\\right)^{" + args[1] + "}";
  if (COERCIONS.has(name) && args.length === 1 && node.argumentType === "Real" && node.resultType === "Complex") {
    return "\\iota_{\\mathbb{R}\\hookrightarrow\\mathbb{C}}\\left(" + args[0] + "\\right)";
  }
  const fn = expressionToTex(node.fn, labels, depth + 1, bound, roles);
  if (fn === null) return null;
  const appliedFn = node.fn.kind === "lambda" ? parenthesized(fn) : fn;
  return args.length ? appliedFn + "\\left(" + args.join(",\\,") + "\\right)" : fn;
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
