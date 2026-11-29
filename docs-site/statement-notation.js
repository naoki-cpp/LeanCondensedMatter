import { leanPrettyToTex } from "./lean-math.js";
import { constantHead, roleOf, MAP_APPLICATIONS } from "./statement-types.js";

export const SYMBOLS = new Map([["Real", "\\mathbb{R}"], ["Complex", "\\mathbb{C}"],
  ["Nat", "\\mathbb{N}"], ["Int", "\\mathbb{Z}"], ["Rat", "\\mathbb{Q}"]]);
export const INFIX = new Map([["Eq", "="], ["Iff", "\\iff"], ["And", "\\land"],
  ["Or", "\\lor"], ["HAdd.hAdd", "+"], ["HSub.hSub", "-"],
  ["HMul.hMul", "\\cdot"], ["HDiv.hDiv", "/"], ["LE.le", "\\le"], ["LT.lt", "<"]]);
// A generic Coe instance with these types need not be the canonical inclusion.
export const COERCIONS = new Set(["Complex.ofReal"]);

export function identifier(name) {
  if (typeof name !== "string" || !name) return null;
  return leanPrettyToTex(name) ?? "\\mathrm{" + name.replace(/[\\{}#$%&_^~]/gu,
    (character) => ({ "\\": "\\backslash{}", "^": "\\textasciicircum{}", "~": "\\textasciitilde{}" }[character] ?? "\\" + character)) + "}";
}

export function parenthesized(tex) { return "\\left(" + tex + "\\right)"; }

function operatorFactor(node, tex) {
  // Juxtaposition is associative, but sums, scalar actions and other compound
  // expressions need explicit grouping when used as factors.
  return node.kind === "var" || constantHead(node) === "HMul.hMul" ? tex : parenthesized(tex);
}

// A matrix element uses the actual recognized application, not an arbitrary
// expression that merely happens to have the same result type.
function matrixElement(left, right, roles) {
  if (left?.kind !== "var" || right?.kind !== "app" || !MAP_APPLICATIONS.has(constantHead(right)) ||
      right.args.length !== 2 || right.args[1]?.kind !== "var") return null;
  const bra = roleOf(left, roles);
  const result = roleOf(right, roles);
  if (bra?.kind !== "hilbert-vector" || result?.kind !== "hilbert-vector" || bra.space !== result.space) return null;
  return { bra: left, operator: right.args[0], ket: right.args[1] };
}

// Both elaborated inner-product forms share the same typed Dirac notation.
function diracInner(left, right, roles, renderOperand) {
  const element = matrixElement(left, right, roles);
  if (element) {
    const op = renderOperand(element.operator);
    if (op !== null) return "\\left\\langle " + identifier(element.bra.name) + "\\middle|" +
      op + "\\middle|" + identifier(element.ket.name) + "\\right\\rangle";
  }
  const bra = roleOf(left, roles);
  const ket = roleOf(right, roles);
  if (left?.kind === "var" && right?.kind === "var" && bra?.kind === "hilbert-vector" &&
      ket?.kind === "hilbert-vector" && bra.space === ket.space) {
    return "\\left\\langle " + identifier(left.name) + "\\middle|" + identifier(right.name) + "\\right\\rangle";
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
// The synthetic index is a display-only bound variable, distinct from Lean identifiers
// (which use \mathrm). Depth distinguishes nested summation indices.
export function operatorNotation(node, args, depth, roles, renderOperand) {
  if (node.fn?.kind !== "const") return null;
  const name = node.fn.name;
  const group = parenthesized;
  if (args.length === 1) {
    const x = args[0];
    switch (name) {
      case "Neg.neg": return "-" + group(x);
      case "Inv.inv": return group(x) + "^{-1}";
      case "Norm.norm": return "\\left\\lVert " + x + "\\right\\rVert";
      case "Star.star": return group(x) + "^{\\star}";
      case "ContinuousLinearMap.adjoint":
      case "Matrix.conjTranspose": return group(x) + "^{\\dagger}";
      case "Matrix.trace": return "\\operatorname{Tr}" + group(x);
      case "NormedSpace.exp":
      case "Real.exp":
      case "Complex.exp": return "\\exp" + group(x);
      case "tsum": {
        const index = "\\mathsf{i}_{" + depth + "}";
        return "\\sum_{" + index + "}" + group(group(x) + group(index));
      }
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
        (node.args[1].kind === "var" ? y : group(y));
    }
    if (name === "Inner.inner" && node.resultType === "Complex") {
      const dirac = diracInner(node.args[0], node.args[1], roles, renderOperand);
      if (dirac !== null) return dirac;
    }
    switch (name) {
      case "Bracket.bracket": return "\\left[" + x + ", " + y + "\\right]";
      case "Inner.inner":
        return "\\left\\langle " + x + ", " + y + "\\right\\rangle" +
          (SYMBOLS.has(node.resultType) ? "_{" + SYMBOLS.get(node.resultType) + "}" : "");
      case "HSMul.hSMul":
      case "SMul.smul": return group(x) + "\\,\\bullet\\," + group(y);
      case "Function.comp":
      case "LinearMap.comp":
      case "ContinuousLinearMap.comp": return group(x) + "\\circ " + group(y);
      case "Finset.sum":
      case "Finset.prod": {
        const index = "\\mathsf{i}_{" + depth + "}";
        const symbol = name === "Finset.sum" ? "\\sum" : "\\prod";
        return symbol + "_{" + index + "\\in " + x + "}" + group(group(y) + group(index));
      }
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
  if (name === "inner" && args.length === 3) {
    if (constantHead(node.args[0]) === "Complex") {
      const dirac = diracInner(node.args[1], node.args[2], roles, renderOperand);
      if (dirac !== null) return dirac;
    }
    return "\\left\\langle " + args[1] + ", " + args[2] + "\\right\\rangle_{" + args[0] + "}";
  }
  return null;
}

