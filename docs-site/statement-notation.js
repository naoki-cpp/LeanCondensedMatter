import { leanPrettyToTex } from "./lean-math.js";
import { constantHead, roleOf, rawRole, MAP_APPLICATIONS } from "./statement-types.js";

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

const SCALAR_DIVISION_TYPES = new Set(["Real", "Complex", "Rat"]);

const BOUNDED_INTERVALS = new Map([
  ["Set.Icc", ["[", "]"]], ["Set.Ico", ["[", ")"]],
  ["Set.Ioc", ["(", "]"]], ["Set.Ioo", ["(", ")"]],
]);

function membershipOperand(node, tex) {
  const name = constantHead(node);
  return node.kind === "arrow" || node.kind === "lambda" ||
    ["Eq", "Iff", "And", "Or", "Not", "LE.le", "LT.lt", "Membership.mem"].includes(name)
    ? parenthesized(tex) : tex;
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

// The same label is used for a normalized representative and its explicit
// underlying vector. No coercion is inferred from an arbitrary wrapper.
function familyLabel(node, roles, renderOperand) {
  if (node?.kind !== "app" || node.fn?.kind !== "var" || node.args.length !== 1) return null;
  const family = roles.get(node.fn.id);
  if (family?.kind !== "family") return null;
  const label = renderOperand(node.fn);
  const argument = renderOperand(node.args[0]);
  if (label === null || argument === null) return null;
  return family.indexed ? label + "_{" + argument + "}" : label + parenthesized(argument);
}

export function typedAtomNotation(node, roles) {
  if (!node.valueType) return null;
  const role = roleOf(node, roles);
  if (node.kind === "text" && node.text === "0") {
    if (rawRole(role, "vector")) return "\\mathbf{0}";
    if (rawRole(role, "operator")) return "\\hat{0}";
  }
  if (rawRole(role, "operator") && constantHead(node) === role.map + ".id") return "\\hat{I}";
  return null;
}

function vectorLabel(node, roles, renderOperand) {
  if (roleOf(node, roles)?.kind === "vector") {
    const family = familyLabel(node, roles, renderOperand);
    if (family !== null) return family;
  }
  if (node?.kind === "var" && roleOf(node, roles)?.kind === "vector") return identifier(node.name);
  if (constantHead(node) === "Subtype.val" && node.args?.length === 1 &&
      roleOf(node.args[0], roles)?.wrapper === "Metric.sphere") return vectorLabel(node.args[0], roles, renderOperand);
  return null;
}

// Only a direct Riesz application supplies a single vector label.
function inducedBraLabel(node, roles, renderOperand) {
  if (!["DFunLike.coe", "FunLike.coe"].includes(constantHead(node)) || node.args?.length !== 2 ||
      !rawRole(roleOf(node, roles), "covector")) return null;
  return vectorLabel(node.args[1], roles, renderOperand);
}

function covectorFactor(node, tex) {
  const name = constantHead(node);
  return ["DFunLike.coe", "FunLike.coe", "ContinuousLinearMap.comp"].includes(name) ? tex : parenthesized(tex);
}

function braNotation(node, roles, renderOperand) {
  const label = vectorLabel(node, roles, renderOperand);
  if (label !== null) return "\\left\\langle " + label + "\\right|";
  const tex = renderOperand(node);
  return tex === null ? null : parenthesized(tex) + "^{\\dagger}";
}

// Both elaborated inner-product forms share the same typed Dirac notation.
function diracInner(left, right, roles, renderOperand) {
  const bra = roleOf(left, roles);
  const ket = roleOf(right, roles);
  if (!rawRole(bra, "vector") || !rawRole(ket, "vector") || bra.space !== ket.space) return null;
  const u = vectorLabel(left, roles, renderOperand);
  const v = vectorLabel(right, roles, renderOperand);
  if (u !== null && v !== null) return "\\left\\langle " + u + "\\middle|" + v + "\\right\\rangle";
  if (u !== null && right.kind === "app" && MAP_APPLICATIONS.has(constantHead(right)) &&
      right.args.length === 2) {
    const w = vectorLabel(right.args[1], roles, renderOperand);
    const op = renderOperand(right.args[0]);
    if (w !== null && op !== null) return "\\left\\langle " + u + "\\middle|" + op + "\\middle|" + w + "\\right\\rangle";
  }
  const leftTex = braNotation(left, roles, renderOperand);
  const rightTex = renderOperand(right);
  return leftTex === null || rightTex === null ? null : leftTex + "\\," + rightTex;
}

export function styledVariable(node, roles) {
  const tex = identifier(node.name);
  if (tex === null) return null;
  const kind = roleOf(node, roles)?.kind;
  if (kind === "operator") return "\\hat{" + tex + "}";
  if (kind === "vector") return "\\left|" + tex + "\\right\\rangle";
  return tex;
}

// Render only known fully qualified constants with the expected explicit arity.
function operatorNotation(node, args, roles, renderOperand) {
  if (node.fn?.kind !== "const") return null;
  const name = node.fn.name;
  if (args.length === 1) {
    const x = args[0];
    const source = roleOf(node.args[0], roles);
    if (source?.wrapper && roleOf(node, roles)?.kind === source.kind &&
        (name === "Subtype.val" || name === "QuantumTheory.DensityOperator.op")) return x;
    if (name === "QuantumTheory.pure" && source?.wrapper === "Metric.sphere") {
      const label = vectorLabel(node.args[0], roles, renderOperand);
      if (label !== null) return x + "\\left\\langle " + label + "\\right|";
    }
    if (REAL_FUNCTIONS.has(name)) return REAL_FUNCTIONS.get(name) + parenthesized(x);
    switch (name) {
      // These predicates mean positive semidefiniteness in the operator order,
      // even when the operand is not recognized by the Dirac role analysis.
      case "LinearMap.IsPositive":
      case "ContinuousLinearMap.IsPositive": return parenthesized(x) + "\\succeq 0";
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
      case "LinearMap.adjoint":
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
    // Render only the field-like scalar cases identified by the catalog.
    // Integer/natural division and entries without type metadata keep Lean's slash.
    if (name === "HDiv.hDiv" && SCALAR_DIVISION_TYPES.has(node.resultType) &&
        node.argumentType === node.resultType) {
      return "\\frac{" + x + "}{" + y + "}";
    }
    // Lean's explicit arguments are (container, element), not source notation order.
    if (name === "Membership.mem") {
      return membershipOperand(node.args[1], y) + "\\in " + membershipOperand(node.args[0], x);
    }
    const interval = BOUNDED_INTERVALS.get(name);
    if (interval) return "\\left" + interval[0] + x + ", " + y + "\\right" + interval[1];
    if (name === "SProd.sprod" && node.argumentType === "Set" && node.resultType === "Set") {
      const factor = (node, tex) => constantHead(node) === name ? parenthesized(tex) : tex;
      return factor(node.args[0], x) + "\\times " + factor(node.args[1], y);
    }
    if (name === "ContinuousLinearMap.id" && rawRole(roleOf(node, roles), "operator")) return "\\hat{I}";
    if (name === "HMul.hMul" && roleOf(node, roles)?.kind === "operator") {
      return operatorFactor(node.args[0], x) + "\\," + operatorFactor(node.args[1], y);
    }
    const result = roleOf(node, roles);
    if (name === "HSMul.hSMul" || name === "SMul.smul") {
      if (rawRole(result, "operator")) return x + "\\," + operatorFactor(node.args[1], y);
      if (rawRole(result, "covector")) return x + "\\," + covectorFactor(node.args[1], y);
      if (rawRole(result, "vector")) return x + "\\," +
        (vectorLabel(node.args[1], roles, renderOperand) !== null ? y : parenthesized(y));
    }
    if (name === "ContinuousLinearMap.comp" && rawRole(result, "covector")) {
      return covectorFactor(node.args[0], x) + "\\," + operatorFactor(node.args[1], y);
    }
    if (MAP_APPLICATIONS.has(name)) {
      if (["DFunLike.coe", "FunLike.coe"].includes(name) &&
          constantHead(node.args[0]) === "QuantumTheory.DensityOperator.expectation" &&
          node.args[0].args?.length === 1) {
        const density = node.args[0].args[0];
        const rho = roleOf(density, roles);
        const op = roleOf(node.args[1], roles);
        if (rho?.wrapper === "QuantumTheory.DensityOperator" && rawRole(op, "operator") &&
            op.map === "ContinuousLinearMap" && rho.space === op.space) {
          if (constantHead(density) === "QuantumTheory.pure") {
            const label = vectorLabel(density.args[0], roles, renderOperand);
            if (label !== null) return "\\left\\langle " + y + "\\right\\rangle_{\\rho_{" + label + "}}";
          }
          if (density.kind === "var") return "\\left\\langle " + y + "\\right\\rangle_{" + identifier(density.name) + "}";
        }
      }
      if (rawRole(result, "covector")) return braNotation(node.args[1], roles, renderOperand);
      if (rawRole(result, "vector")) {
        return operatorFactor(node.args[0], x) + "\\," +
          (vectorLabel(node.args[1], roles, renderOperand) !== null ? y : parenthesized(y));
      }
      const left = roleOf(node.args[0], roles);
      const right = roleOf(node.args[1], roles);
      if (["DFunLike.coe", "FunLike.coe"].includes(name) &&
          left?.kind === "homomorphism" && node.args[0].kind === "var") {
        return x + parenthesized(y);
      }
      if (rawRole(left, "covector") && rawRole(right, "vector") && left.space === right.space &&
          ["DFunLike.coe", "FunLike.coe"].includes(name)) {
        const bra = inducedBraLabel(node.args[0], roles, renderOperand);
        const ket = vectorLabel(node.args[1], roles, renderOperand);
        if (bra !== null && ket !== null) return "\\left\\langle " + bra + "\\middle|" + ket + "\\right\\rangle";
        return covectorFactor(node.args[0], x) + "\\," +
          (ket !== null ? y : parenthesized(y));
      }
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
  // The q-commutator specializes to both CAR and CCR signs. Keep
  // the sign visible unless its identity can be established from the tree.
  if (name === "ScalarExchange.qCommutator" && args.length === 3) {
    const sign = node.args[0];
    // Do not guess a numeral from a bare OfNat.ofNat node: the old
    // presentation schema may have omitted its implicit Nat index.
    if (sign.kind === "text" && sign.text === "1") return "\\left[" + args[1] + ", " + args[2] + "\\right]";
    if (sign.kind === "text" && sign.text === "-1") return "\\left\\{" + args[1] + ", " + args[2] + "\\right\\}";
    return "\\left[" + args[1] + ", " + args[2] + "\\right]_{" + args[0] + "}";
  }
  if (name === "InnerProductSpace.rankOne" && args.length === 3 && constantHead(node.args[0]) === "Complex" &&
      rawRole(roleOf(node.args[1], roles), "vector") && rawRole(roleOf(node.args[2], roles), "vector")) {
    const bra = braNotation(node.args[2], roles, renderOperand);
    if (bra !== null) return args[1] + bra;
  }
  // Mathlib's explicit scalar inner-product notation may retain the scalar argument.
  if ((name === "Inner.inner" || name === "inner") && args.length === 3) {
    return innerNotation(node.args[1], node.args[2], args[1], args[2], args[0],
      roles, renderOperand, constantHead(node.args[0]) === "Complex");
  }
  return null;
}

// The catalog records the actual operator index of the trace proof's type.
export function traceNotation(node, renderOperand) {
  if (constantHead(node) !== "ContinuousLinearMap.IsTraceClass.trace" ||
      node.args?.length !== 1 || !node.traceTarget) return null;
  const target = renderOperand(node.traceTarget);
  return target === null ? null : "\\operatorname{Tr}" + parenthesized(target);
}

export function applicationNotation(node, args, roles, renderOperand) {
  const atom = typedAtomNotation(node, roles);
  if (atom !== null) return atom;
  const family = familyLabel(node, roles, renderOperand);
  if (family !== null) {
    const kind = roleOf(node, roles)?.kind;
    if (kind === "vector") return "\\left|" + family + "\\right\\rangle";
    if (kind === "operator") {
      const label = renderOperand(node.fn);
      const argument = args[0];
      return "\\hat{" + label + "}" + (roles.get(node.fn.id).indexed ? "_{" + argument + "}" : parenthesized(argument));
    }
  }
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
