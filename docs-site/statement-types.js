export function head(node) { return node?.kind === "app" ? node.fn?.name : node?.name; }
export function argumentsOf(node) { return node?.kind === "app" && Array.isArray(node.args) ? node.args : []; }
function isVar(node, id) { return node?.kind === "var" && node.id === id; }
export function constantHead(node) {
  const fn = node?.kind === "app" ? node.fn : node;
  return fn?.kind === "const" ? fn.name : undefined;
}

// A semilinear self-map is not necessarily a complex-linear operator.
// Require the actual RingHom.id Complex and the same Hilbert-space variable.
function typeRole(type, isHilbert, depth = 0) {
  if (!type || depth > 32) return undefined;
  if (type.kind === "arrow") {
    const result = typeRole(type.codomain, isHilbert, depth + 1);
    if (result?.kind !== "vector" && result?.kind !== "operator") return undefined;
    return { kind: "family", result, indexed: ["Nat", "Int", "Fin"].includes(constantHead(type.domain)) };
  }
  const name = constantHead(type);
  const args = argumentsOf(type);
  if (args.length === 0 && (name === "Real" || name === "Complex")) return { kind: "scalar", field: name };
  if (args.length === 1 && ["QuantumTheory.Observable", "QuantumTheory.DensityOperator"].includes(name)) {
    return { kind: "operator",
      wrapper: name, space: args[0]?.kind === "var" ? args[0].id : undefined,
      hilbert: args[0]?.kind === "var" && isHilbert(args[0].id) };
  }
  if ((name === "Set.Elem" || name === "Subtype") && args.length === 1 &&
        constantHead(args[0]) === "Metric.sphere") {
      const sphere = args[0];
      const [center, radius] = argumentsOf(sphere);
      if (sphere.ambientType?.kind === "var" && isHilbert(sphere.ambientType.id) &&
          center?.kind === "text" && center.text === "0" && radius?.kind === "text" && radius.text === "1") {
        return { kind: "vector", wrapper: "Metric.sphere", space: sphere.ambientType.id, hilbert: true };
      }
  }
  if (type.kind === "var" && isHilbert(type.id)) return { kind: "vector", space: type.id };
  if (["LinearMap", "ContinuousLinearMap"].includes(name) && args.length === 3 &&
      constantHead(args[0]) === "RingHom.id" && argumentsOf(args[0]).length === 1 &&
      constantHead(argumentsOf(args[0])[0]) === "Complex" &&
      args[1]?.kind === "var" && isVar(args[2], args[1].id) && isHilbert(args[1].id)) {
    return { kind: "operator", space: args[1].id, map: name };
  }
  if (["LieHom", "AlgHom", "LinearMap", "ContinuousLinearMap"].includes(name) && args.length === 3) {
    return { kind: "homomorphism" };
  }
  return undefined;
}

function variableRoles(bindings, hilbertSpaces) {
  const roles = new Map([...hilbertSpaces].map((id) => [id, { kind: "space" }]));
  for (const binder of bindings) {
    if (binder.role !== "variable") continue;
    const role = typeRole(binder.type, (id) => hilbertSpaces.has(id));
    if (role) roles.set(binder.id, role);
  }
  return roles;
}

export const MAP_APPLICATIONS = new Set(["DFunLike.coe", "FunLike.coe", "LinearMap.toFun", "ContinuousLinearMap.toFun"]);
const ADDITIVE_BINARY = new Set(["HAdd.hAdd", "HSub.hSub"]);
const OPERATOR_BINARY = new Set([...ADDITIVE_BINARY, "HMul.hMul", "LinearMap.comp", "ContinuousLinearMap.comp"]);

export function rawRole(role, kind) { return role?.kind === kind && !role.wrapper; }

function sameMapRole(left, right, kind) {
  return rawRole(left, kind) && rawRole(right, kind) &&
    left.space === right.space && left.map === right.map;
}

// A Bra denotes the conjugate-linear Riesz image, not an arbitrary dual map.
function isRieszMap(node, space) {
  const name = constantHead(node);
  const args = argumentsOf(node);
  if (constantHead(args[0]) !== "Complex") return false;
  if (name === "innerSL") return args.length === 1;
  return ["InnerProductSpace.toDual", "InnerProductSpace.toDualMap"].includes(name) &&
    args.length === 2 && isVar(args[1], space);
}

// Infer only the small closed algebra of operations on already recognized
// endomorphisms. A result head by itself does not establish the domain.
export function roleOf(node, roles, depth = 0) {
  if (!node || depth > 32) return undefined;
  if (node.kind === "var") return roles.get(node.id);
  if (node.valueType && ((node.kind === "text" && node.text === "0") ||
      ["LinearMap.id", "ContinuousLinearMap.id"].includes(constantHead(node)))) {
    const role = typeRole(node.valueType, (id) => roles.get(id)?.kind === "space");
    if (node.kind === "text") return rawRole(role, "operator") || (node.text === "0" && rawRole(role, "vector")) ? role : undefined;
    return rawRole(role, "operator") && constantHead(node) === role.map + ".id" ? role : undefined;
  }
  if (node.kind !== "app" || !Array.isArray(node.args)) return undefined;
  if (node.fn?.kind === "var" && node.args.length === 1) {
    const family = roles.get(node.fn.id);
    return family?.kind === "family" ? family.result : undefined;
  }
  if (node.fn?.kind !== "const") return undefined;
  const name = node.fn.name;
  const [a, b] = node.args;
  if (name === "ContinuousLinearMap.id" && node.args.length === 2 &&
      constantHead(a) === "Complex" && b?.kind === "var" && roles.get(b.id)?.kind === "space") {
    return { kind: "operator", space: b.id, map: "ContinuousLinearMap" };
  }
  if (node.args.length === 1) {
    const operand = roleOf(a, roles, depth + 1);
    if (name === "QuantumTheory.pure" && operand?.wrapper === "Metric.sphere" && operand.space !== undefined) {
      return { kind: "operator", wrapper: "QuantumTheory.DensityOperator", space: operand.space };
    }
    if (name === "Subtype.val" && operand?.wrapper === "Metric.sphere" && operand.hilbert) {
      return { kind: "vector", space: operand.space };
    }
    if (((name === "Subtype.val" && operand?.wrapper === "QuantumTheory.Observable") ||
        (name === "QuantumTheory.DensityOperator.op" && operand?.wrapper === "QuantumTheory.DensityOperator")) &&
        operand.space !== undefined && node.resultType === "ContinuousLinearMap") {
      return { kind: "operator", space: operand.space, map: "ContinuousLinearMap" };
    }
    if ((rawRole(operand, "operator") || rawRole(operand, "covector")) && node.resultType === operand.map &&
        (name === "Neg.neg" || (operand.kind === "operator" && name === operand.map + ".adjoint"))) return operand;
  }
  if (node.args.length === 2) {
    const left = roleOf(a, roles, depth + 1);
    const right = roleOf(b, roles, depth + 1);
    if (OPERATOR_BINARY.has(name) && sameMapRole(left, right, "operator") && node.resultType === left.map &&
        (!name.endsWith(".comp") || name === left.map + ".comp")) return left;
    if (ADDITIVE_BINARY.has(name) && sameMapRole(left, right, "covector") && node.resultType === left.map) return left;
    if (name === "ContinuousLinearMap.comp" && rawRole(left, "covector") &&
        rawRole(right, "operator") && left.space === right.space &&
        left.map === "ContinuousLinearMap" && right.map === left.map && node.resultType === left.map) return left;
    if ((name === "HSMul.hSMul" || name === "SMul.smul") && left?.kind === "scalar" &&
        left.field === "Complex" && (rawRole(right, "operator") || rawRole(right, "covector")) &&
        node.resultType === right.map) return right;
    if (name === "SMul.smul" && left?.kind === "scalar" && left.field === "Complex" && rawRole(right, "vector")) return right;
    if (MAP_APPLICATIONS.has(name) && rawRole(left, "operator") &&
        rawRole(right, "vector") && left.space === right.space &&
        (!name.endsWith(".toFun") || name === left.map + ".toFun")) {
      return { kind: "vector", space: left.space };
    }
    if (["DFunLike.coe", "FunLike.coe"].includes(name) && rawRole(right, "vector") &&
        isRieszMap(a, right.space)) return { kind: "covector", space: right.space, map: "ContinuousLinearMap" };
  }
  return undefined;
}

export function statementContext(bindings) {
  const covered = new Set();
  const settings = [];
  const hilbertSpaces = new Set();
  for (const type of bindings.filter((binder) => binder.role === "type")) {
    const norm = bindings.find((binder) => binder.role === "instance" && head(binder.type) === "NormedAddCommGroup" &&
      argumentsOf(binder.type).length === 1 && isVar(argumentsOf(binder.type)[0], type.id));
    const inner = bindings.find((binder) => binder.role === "instance" && head(binder.type) === "InnerProductSpace" &&
      argumentsOf(binder.type).length === 2 && head(argumentsOf(binder.type)[0]) === "Complex" &&
      isVar(argumentsOf(binder.type)[1], type.id) && binder.instanceRoots?.includes(norm?.id));
    const complete = bindings.find((binder) => binder.role === "instance" && head(binder.type) === "CompleteSpace" &&
      argumentsOf(binder.type).length === 1 && isVar(argumentsOf(binder.type)[0], type.id) &&
      binder.instanceRoots?.includes(norm?.id));
    if (norm && inner && complete) {
      settings.push({ name: type.name, text: "complex Hilbert space", evidence: [norm, inner, complete] });
      hilbertSpaces.add(type.id);
      for (const binder of [type, norm, inner, complete]) covered.add(binder.id);
    } else if (norm && !inner) {
      const space = bindings.find(binder => binder.role === "instance" &&
        constantHead(binder.type) === "NormedSpace" && argumentsOf(binder.type).length === 2 &&
        constantHead(binder.type.args[0]) === "Real" && isVar(binder.type.args[1], type.id) &&
        binder.instanceRoots?.includes(norm.id));
      if (space) {
        settings.push({ name: type.name, text: "real normed vector space", evidence: [norm, space] });
        for (const binder of [type, norm, space]) covered.add(binder.id);
      }
    }
  }
  return { covered, settings, roles: variableRoles(bindings, hilbertSpaces) };
}
