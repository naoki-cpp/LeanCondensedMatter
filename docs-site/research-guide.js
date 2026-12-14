import { roadmapSection } from "./roadmap.js";

// Only display editorial summaries when the corresponding theorem is in the
// filtered catalog and the same axiom check as the map counts succeeds.
const results = [
  ["QuantumTheory.isPureDensity_iff_purity_eq_one",
    "When is a quantum state pure?",
    "A density operator ρ represents a pure state exactly when its purity Tr(ρ²) equals one."],
  ["QuantumTheory.Models.KronigPenney.allowedBandEnergy_iff_exists_bloch",
    "Which energies lie in an allowed band?",
    "In the Kronig–Penney model with positive period, an energy in the model’s domain is allowed exactly when some admissible wave vector satisfies the Bloch condition."],
  ["SecondQuantization.Bosonic.completedFreeHeatOperator_trace_eq_grandCanonicalPartitionFunction_zero",
    "What does the heat trace count?",
    "For free bosons at positive inverse temperature with nonnegative mode energies and summable Gibbs weights, the heat trace equals the grand partition function at zero chemical potential."],
  ["Finpartition.momentFromCumulant_cumulantFromMoment",
    "Can cumulants recover moments?",
    "On a nonempty finite set, summing products of cumulants over set partitions recovers the original moment."],
  ["SecondQuantization.Fermionic.iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude",
    "Which diagrams contribute to the logarithm?",
    "For the finite-dimensional fermionic model with even interaction widths and nonnegative inverse temperature, positive-order derivatives at zero of the normalized log partition function are sums of connected Wick diagram amplitudes."],
  ["QuantumTheory.purity_le_one",
    "How large can purity be?",
    "The sum of the squared eigenvalues of a density operator is at most one."],
];

const examples = [
  ["free-fermion-entropy", "Free-fermion entropy in the finite grand canonical ensemble", ["SecondQuantization.Fermionic.Thermal"]],
  ["fermionic-lct-low-order", "Low-order fermionic linked-cluster identities", ["SecondQuantization.Fermionic.Diagrammatics"]],
  ["finite-response-evaluation", "From finite response to electrical conductivity", ["Transport", "QuantumTheory.LinearResponse"]],
];

const topics = new Map([
  ["QuantumTheory", "States, observables, thermal equilibrium and linear response."],
  ["Models", "Concrete systems including the Kronig–Penney lattice, spin waves and massive Dirac bands."],
  ["SecondQuantization", "Bosonic and fermionic Fock spaces, thermal averages and diagram expansions."],
  ["Math", "Operator theory, analysis and the combinatorics behind the physics."],
  ["Transport", "Conductivity, reciprocity and the effects of disorder."],
  ["QuantumMechanics", "Single-particle evolution, probability currents and continuity equations."],
  ["Crystal", "Lattice translations, reciprocal space and crystal symmetry."],
]);

export function readingGuide(node) {
  const entries = new Map(node.entries.map(entry => [entry.name, entry]));
  const highlights = [];
  for (const [name, question, answer] of results) {
    const entry = entries.get(name);
    if (entry?.kind === "theorem" && Array.isArray(entry.axioms) && !entry.axioms.includes("sorryAx")) {
      highlights.push({ entry, question, answer });
      if (highlights.length === 3) break;
    }
  }

  const uses = new Map();
  for (const entry of node.entries) {
    for (const name of new Set(entry.dependencies ?? [])) {
      if (entry.name !== name && entries.has(name)) uses.set(name, (uses.get(name) ?? 0) + 1);
    }
  }
  const references = [...uses].map(([name, count]) => ({ entry: entries.get(name), count }))
    .filter(({ entry }) => !entry.name.startsWith("_private.") && !entry.generated)
    .sort((a, b) => b.count - a.count || a.entry.name.localeCompare(b.entry.name))
    .slice(0, 5);
  return { highlights, references };
}

function element(tag, text = "") {
  const el = document.createElement(tag);
  el.textContent = text;
  return el;
}

function action(label, callback) {
  const button = element("button", label);
  button.type = "button";
  button.addEventListener("click", callback);
  return button;
}

export function renderGuide(guide, node, browse, select, openMap) {
  const { highlights, references } = readingGuide(node);
  guide.replaceChildren();
  const title = element("h2", node.parent ? node.name.replace(/([a-z])([A-Z])/g, "$1 $2") : "Research Guide & Roadmap");
  title.id = "guide-title";
  if (node.parent) {
    const trail = element("nav");
    trail.className = "guide-trail";
    trail.setAttribute("aria-label", "Research Guide hierarchy");
    const ancestors = [];
    for (let parent = node.parent; parent; parent = parent.parent) ancestors.unshift(parent);
    for (const ancestor of ancestors) {
      trail.append(action(ancestor.parent ? ancestor.name : "Research Guide", () => browse(ancestor.path)));
    }
    guide.append(trail);
  }
  title.tabIndex = -1;
  const introduction = element("p", node.parent
    ? topics.get(node.path) ?? `Explore the ${node.visibleCounts.total.toLocaleString("en")} declarations in ${node.path}.`
    : "Start with a physics question, read its formal statement in Lean, or follow the roadmap from open questions to proved results.");
  introduction.className = "guide-intro";
  guide.append(title, introduction);
  if (node.parent) {
    const mapLink = action("Open in Explorer →", () => openMap(node.path));
    mapLink.className = "guide-map-link";
    guide.append(mapLink);
  }
  if (highlights.length) {
    const grid = element("div");
    grid.className = "guide-results";
    for (const { entry, question, answer } of highlights) {
      const article = element("article");
      article.append(element("small", entry.module.replace(/^LeanCondensedMatter\./, "")),
        element("h3", question), element("p", answer),
        action("Read theorem →", () => select(entry.name)));
      grid.append(article);
    }
    guide.append(grid);
  }
  guide.append(roadmapSection(node.path));
  const columns = element("div");
  columns.className = "guide-columns";
  const children = [...node.children.values()].sort((a, b) => a.name.localeCompare(b.name));
  if (children.length) {
    const areas = element("section");
    areas.append(element("h3", node.parent ? "Submodules" : "Research areas"));
    for (const child of children) {
      const row = action("", () => browse(child.path));
      row.append(element("strong", child.name.replace(/([a-z])([A-Z])/g, "$1 $2")),
        element("span", child.visibleCounts.total.toLocaleString("en") + (child.visibleCounts.total === 1 ? " declaration" : " declarations")));
      if (topics.has(child.path)) row.append(element("small", topics.get(child.path)));
      areas.append(row);
    }
    columns.append(areas);
  }
  const list = element("section");
  list.append(element("h3", references.length ? "Most referenced here" : "Declarations"));
  if (references.length) list.append(element("p", "Counts show how many other declarations in this section directly depend on each entry."));
  const items = references.length ? references : node.entries.slice(0, 5).map(entry => ({ entry }));
  for (const { entry, count } of items) {
    const row = action("", () => select(entry.name));
    row.append(element("strong", entry.name), element("span", count ? `${count} ${count === 1 ? "use" : "uses"}` : entry.kind));
    if (entry.docString?.trim()) row.append(element("small", entry.docString.trim()));
    list.append(row);
  }
  columns.append(list);
  guide.append(columns);
  const related = examples.filter(([, , paths]) => paths.some(path =>
    !node.path || path === node.path || path.startsWith(node.path + ".") || node.path.startsWith(path + ".")));
  if (related.length) {
    const reading = element("section");
    reading.className = "guide-examples";
    reading.append(element("h3", "Worked examples"));
    for (const [slug, topic] of related) {
      const link = element("a", topic + " ↗");
      link.href = "https://github.com/naoki-cpp/LeanCondensedMatter/blob/main/docs/examples/" + slug + ".md";
      reading.append(link);
    }
    guide.append(reading);
  }
  guide.hidden = !node.entries.length;
  return title;
}
