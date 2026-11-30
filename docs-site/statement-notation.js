import { leanPrettyToTex } from "./lean-math.js";
import { constantHead, roleOf, MAP_APPLICATIONS } from "./statement-types.js";

export const SYMBOLS = new Map([["Real", "\\mathbb{R}"], ["Complex", "\\mathbb{C}"],
  ["Nat", "\\mathbb{N}"], ["Int", "\\mathbb{Z}"], ["Rat", "\\mathbb{Q}"]]);
export const INFIX = new Map([["Eq", "="], ["Iff", "\\iff"], ["And", "\\land"],
  ["Or", "\\lor"], ["HAdd.hAdd", "+"], ["HSub.hSub", "-"],
  ["HMul.hMul", "\\cdot"], ["HDiv.hDiv", "/"], ["LE.le", "\\le"], ["LT.lt", "<"]]);

export function identifier(name) {
  if (typeof name !== "string" || !name) return null;
  return leanPrettyToTex(name) ?? "\\mathrm{" + name.replace(/[\\{}#$%&_^~]/gu,
    (character) => ({ "\\": "\\backslash{}", "^": "\\textasciicircum{}", "~": "\\textasciitilde{}" }[character] ?? "\\" + character)) + "}";
}

export function parenthesized(tex) { return "\\left(" + tex + "\\right)"; }

function innerNotation(left, right, x, y, field, roles, renderOperand, complex) {
  if (complex) {
    const dirac = diracInner(left, right, roles, renderOperand);
    if (dirac !== null) return dirac;
  }
  return "\\left\\langle " + x + ", " + y + "\\right\\rangle" +
    (field ? "_{" + field + "}" : "");
}

const REAL_FUNCTIONS = new Map([
  ["Real.log", "\\log"], ["Real.sin", "\\sin"], ["Real.cos", "\\cos"],
  ["Real.tan", "\\tan"], ["Real.sinh", "\\sinh"], ["Real.cosh", "\\cosh"],
  ["Real.tanh", "\\tanh"],
]);

// Synthetic names distinguish nested binders from Lean identifiers.
export function displayIndex(depth, prefix = "i") {
  return "\\mathsf{" + prefix + "}_{" + depth + "}";
}

// Both lambda sums and sums of supplied functions use the same domain,
// operator, and index rules. The caller owns lexical scope and recursion.
export function summationNotation(node, depth, render, renderLambda) {
  const name = constantHead(node);
  const finite = name === "Finset.sum" || name === "Finset.prod";
  if ((!finite && name !== "tsum") || node.args.length !== (finite ? 2 : 1)) return null;
  const fn = node.args.at(-1);
  const domain = finite ? render(node.args[0]) : null;
  if (finite && domain === null) return null;
  const parts = renderLambda(fn);
  const index = parts?.index ?? displayIndex(depth);
  const range = finite ? domain : parts?.type;
  const fnTex = parts ? null : render(fn);
  if (!parts && fnTex === null) return null;
  const body = parts?.body ?? parenthesized(fnTex) + parenthesized(index);
  const symbol = name === "Finset.prod" ? "\\prod" : "\\sum";
  return symbol + "_{" + index + (range == null ? "" : "\\in " + range) + "}" + parenthesized(body);
}

function operatorFactor(node, tex) {
  // Juxtaposition is associative, but sums, scalar actions and other compound
  // expressions need explicit grouping when used as factors.
  return node.kind === "var" || constantHead(node) === "HMul.hMul" ? tex : parenthesized(tex);
}

// Both elaborated inner-product forms share the same typed Dirac notation.
// Matrix elements require an actual recognized operator application.
function diracInner(left, right, roles, renderOperand) {
  if (left?.kind !== "var") return null;
  const bra = roleOf(left, roles);
  const ket = roleOf(right, roles);
  if (bra?.kind !== "hilbert-vector" || ket?.kind !== "hilbert-vector" || bra.space !== ket.space) return null;
  const prefix = "\\left\\langle " + identifier(left.name) + "\\middle|";
  if (right.kind === "var") return prefix + identifier(right.name) + "\\right\\rangle";
  if (right.kind === "app" && MAP_APPLICATIONS.has(constantHead(right)) &&
      right.args.length === 2 && right.args[1]?.kind === "var") {
    const op = renderOperand(right.args[0]);
    if (op !== null) return prefix + op + "\\middle|" + identifier(right.args[1].name) + "\\right\\rangle";
  }
  return null;
}

export function styledVariable(node, roles) {
  const tex = identifier(node.name);
  if (tex === null) return null;
  const kind = roleOf(node, roles)?.kind;
  if (kind === "operator" || kind === "operator-wrapper") return "\\hat{" + tex + "}";
  if (kind === "ket" || kind === "hilbert-vector") return "\\left|" + tex + "\\right\\rangle";
  return tex;
}

// Render only known fully qualified constants with the expected explicit arity.
function operatorNotation(node, args, roles, renderOperand) {
  if (node.fn?.kind !== "const") return null;
  const name = node.fn.name;
  if (args.length === 1) {
    const x = args[0];
    if (REAL_FUNCTIONS.has(name)) return REAL_FUNCTIONS.get(name) + parenthesized(x);
    switch (name) {
      case "Neg.neg": return "-" + parenthesized(x);
      case "Inv.inv": return parenthesized(x) + "^{-1}";
      case "Norm.norm":
      case "norm": return "\\left\\lVert " + x + "\\right\\rVert";
      case "abs": return "\\left|" + x + "\\right|";
      case "Real.sqrt": return "\\sqrt{" + x + "}";
      case "Complex.re":
      case "RCLike.re": return "\\operatorname{Re}" + parenthesized(x);
      case "Complex.im":
      case "RCLike.im": return "\\operatorname{Im}" + parenthesized(x);
      case "Complex.normSq": return "\\left|" + x + "\\right|^{2}";
      case "Star.star":
        return node.argumentType === "Complex" && node.resultType === "Complex"
          ? "\\overline{" + x + "}" : parenthesized(x) + "^{\\star}";
      case "ContinuousLinearMap.adjoint":
      case "Matrix.conjTranspose": return parenthesized(x) + "^{\\dagger}";
      case "Matrix.trace": return "\\operatorname{Tr}" + parenthesized(x);
      case "Matrix.transpose": return parenthesized(x) + "^{\\mathsf T}";
      case "NormedSpace.exp":
      case "Real.exp":
      case "Complex.exp": return "\\exp" + parenthesized(x);
      default: return null;
    }
  }
  if (args.length === 2) {
    const [x, y] = args;
    if (name === "HMul.hMul" && roleOf(node, roles)?.kind === "operator") {
      return operatorFactor(node.args[0], x) + "\\," + operatorFactor(node.args[1], y);
    }
    if ((name === "HSMul.hSMul" || name === "SMul.smul") && roleOf(node, roles)?.kind === "operator") {
      return x + "\\," + operatorFactor(node.args[1], y);
    }
    if (MAP_APPLICATIONS.has(name) && roleOf(node, roles)?.kind === "hilbert-vector") {
      return operatorFactor(node.args[0], x) + "\\," +
        (node.args[1].kind === "var" ? y : parenthesized(y));
    }
    switch (name) {
      case "Bracket.bracket": return "\\left[" + x + ", " + y + "\\right]";
      case "Inner.inner":
      case "inner":
        return innerNotation(node.args[0], node.args[1], x, y, SYMBOLS.get(node.resultType),
          roles, renderOperand, node.resultType === "Complex");
      case "Dist.dist":
      case "dist": return "d" + parenthesized(x + ", " + y);
      case "dotProduct": return parenthesized(x) + "\\cdot " + parenthesized(y);
      case "HSMul.hSMul":
      case "SMul.smul": return parenthesized(x) + "\\,\\bullet\\," + parenthesized(y);
      case "Function.comp":
      case "LinearMap.comp":
      case "ContinuousLinearMap.comp": return parenthesized(x) + "\\circ " + parenthesized(y);
      default: return null;
    }
  }
  // The project uses one fixed-sign bracket for both CAR and CCR. Keep
  // the sign visible unless its identity can be established from the tree.
  if (name === "ScalarExchange.zetaCommutator" && args.length === 3) {
    const sign = node.args[0];
    // Do not guess a numeral from a bare OfNat.ofNat node: the old
    // presentation schema may have omitted its implicit Nat index.
    if (sign.kind === "text" && sign.text === "1") return "\\left[" + args[1] + ", " + args[2] + "\\right]";
    if (sign.kind === "text" && sign.text === "-1") return "\\left\\{" + args[1] + ", " + args[2] + "\\right\\}";
    return "\\left[" + args[1] + ", " + args[2] + "\\right]_{" + args[0] + "}";
  }
  if (name === "InnerProductSpace.rankOne" && args.length === 3 && constantHead(node.args[0]) === "Complex" &&
      node.args[1]?.kind === "var" && node.args[2]?.kind === "var" &&
      roleOf(node.args[1], roles)?.kind === "hilbert-vector" &&
      roleOf(node.args[2], roles)?.kind === "hilbert-vector") {
    return args[1] + "\\left\\langle " + identifier(node.args[2].name) + "\\right|";
  }
  // Mathlib's explicit scalar inner-product notation may retain the scalar argument.
  if ((name === "Inner.inner" || name === "inner") && args.length === 3) {
    return innerNotation(node.args[1], node.args[2], args[1], args[2], args[0],
      roles, renderOperand, constantHead(node.args[0]) === "Complex");
  }
  return null;
}

export function applicationNotation(node, args, roles, renderOperand) {
  const special = operatorNotation(node, args, roles, renderOperand);
  if (special !== null) return special;
  const name = constantHead(node);
  if (INFIX.has(name) && args.length === 2) {
    return parenthesized(args[0]) + " " + INFIX.get(name) + " " + parenthesized(args[1]);
  }
  if (name === "Not" && args.length === 1) return "\\lnot" + parenthesized(args[0]);
  if (name === "HPow.hPow" && args.length === 2) return parenthesized(args[0]) + "^{" + args[1] + "}";
  // A generic Coe instance need not be the canonical real-to-complex inclusion.
  if (name === "Complex.ofReal" && args.length === 1 && node.argumentType === "Real" && node.resultType === "Complex") {
    return "\\iota_{\\mathbb{R}\\hookrightarrow\\mathbb{C}}" + parenthesized(args[0]);
  }
  return null;
}
