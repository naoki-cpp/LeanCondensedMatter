import { buildStatementModel } from "./statement-model.js";
import { renderLeanMath, renderTexMath } from "./lean-math.js";

function element(tag, text, className = "") {
  const result = document.createElement(tag);
  result.textContent = text;
  result.className = className;
  return result;
}

function leanDetails(title, text) {
  const details = element("details", "", "lean-source");
  details.append(element("summary", title), element("pre", text));
  return details;
}

export function renderStatement(container, entry) {
  const presentation = entry.structuredStatement;
  const exposesBody = entry.kind === "def" || entry.kind === "abbrev";
  const model = buildStatementModel(exposesBody || !presentation ? presentation : { ...presentation, definitionBody: undefined });
  if (!model) {
    renderLeanMath(container, entry.statement);
    return;
  }
  container.classList.add("statement-presentation");
  function section(title) {
    container.append(element("h4", title, "statement-section-title"));
  }
  function row(item, { named = true, includeSource = false, conclusion = false, parent = container } = {}) {
    const wrapper = element("div", "", conclusion ? "statement-row statement-conclusion" : "statement-row");
    if (named) wrapper.append(element("code", item.name + " :", "statement-variable"));
    const formula = element("div", "", "statement-expression");
    renderTexMath(formula, item.tex, item.typeText ?? item.text ?? "", { includeSource });
    wrapper.append(formula);
    parent.append(wrapper);
  }
  const hasConclusion = entry.kind === "theorem" || entry.kind === "axiom";
  function result(title) {
    container.append(element("h4", title, "statement-section-title statement-result-title"));
    row(model.conclusion, { named: false, conclusion: true });
  }
  if (hasConclusion) result("Conclusion");
  if (model.settings.length) {
    section("Setting");
    for (const setting of model.settings) {
      container.append(element("p", setting.name + ": " + setting.text, "statement-setting"));
      container.append(leanDetails("Underlying typeclass assumptions", setting.evidence.map((binder) => binder.typeText).join("\n")));
    }
  }
  if (model.assumptions.length) {
    const group = element("details", "", "lean-source statement-assumptions");
    group.open = model.assumptions.length <= 3;
    group.append(element("summary", "Assumptions (" + model.assumptions.length + ")"));
    container.append(group);
    for (const assumption of model.assumptions) row(assumption, { named: assumption.role !== "instance", parent: group });
  }
  if (model.variables.length) {
    section("Variables");
    for (const variable of model.variables) row(variable);
  }
  if (!hasConclusion) result("Result type");
  if (model.fields.length) {
    section("Structure fields");
    container.append(element("p", "Field types are shown for a value named self.", "math-fallback-note"));
    for (const field of model.fields) row(field, { includeSource: true });
  }
  if (model.symbols.length) {
    const key = element("details", "", "lean-source");
    key.append(element("summary", "Symbol names"));
    const list = element("dl", "", "statement-symbols");
    for (const [full, short] of model.symbols) {
      list.append(element("dt", short), element("dd", full));
    }
    key.append(list);
    container.append(key);
  }
  container.append(leanDetails("Original Lean statement", entry.statement));
}

// The definition body shares the statement telescope and symbol key. Never expose
// theorem proofs or opaque values, even if a catalog contains unexpected fields.
export function renderStructuredDefinition(container, entry) {
  if (entry.kind !== "def" && entry.kind !== "abbrev") return false;
  const body = buildStatementModel(entry.structuredStatement)?.definitionBody;
  if (!body) return false;
  renderTexMath(container, body.tex, body.text);
  return true;
}
