import { actionButton, element } from "./ui-elements.js";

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

const PAGE_SIZE = 20;

export function reviewLabels(entry) {
  return Array.isArray(entry.reviewQueues)
    ? entry.reviewQueues.map((tag) => REVIEW_QUEUES.get(tag)).filter(Boolean) : [];
}

// Browse the existing region rows, already ordered by the catalog. Never infer
// a queue from raw structural flags or load complete statement/evidence shards.
export function mountReviewQueue(panel, { groups, loadRegion, onOpenDeclaration }) {
  const region = panel.querySelector("[data-review-region]");
  const category = panel.querySelector("[data-review-category]");
  const status = panel.querySelector("[data-review-status]");
  const results = panel.querySelector("[data-review-results]");
  const navigation = panel.querySelector("[data-review-navigation]");
  const groupsByName = new Map(groups.map((group) => [group.module, group]));
  let entries = [];
  let page = 0;
  let revision = 0;

  const addOption = (select, value, label) => {
    const option = element("option", "", label);
    option.value = value;
    select.append(option);
  };
  for (const name of groupsByName.keys()) {
    addOption(region, name, name === "LeanCondensedMatter" ? "Project root" :
      name.replace(/^LeanCondensedMatter\./u, ""));
  }
  for (const [tag, label] of REVIEW_QUEUES) addOption(category, tag, label);

  function render() {
    const tag = category.value;
    const matches = tag === "*" ? entries : entries.filter((entry) => entry.reviewQueues.includes(tag));
    const start = page * PAGE_SIZE;
    const end = Math.min(start + PAGE_SIZE, matches.length);
    status.textContent = matches.length ? `Showing ${start + 1}–${end} of ${matches.length} declarations.` :
      "No matching entries in this published catalog region.";
    results.replaceChildren(...matches.slice(start, end).map(({ name }) =>
      actionButton(name, () => onOpenDeclaration(name))));
    previous.disabled = page === 0;
    next.disabled = end === matches.length;
    navigation.hidden = matches.length <= PAGE_SIZE;
  }

  const previous = actionButton("Previous page", () => { page -= 1; render(); });
  const next = actionButton("Next page", () => { page += 1; render(); });
  navigation.append(previous, next);

  async function changeRegion() {
    const request = ++revision;
    const group = groupsByName.get(region.value);
    page = 0;
    entries = [];
    results.replaceChildren();
    navigation.hidden = true;
    category.disabled = true;
    status.textContent = group ? "Loading compiled review entries…" : "Choose a region.";
    if (!group) return;
    try {
      const rows = await loadRegion(group);
      if (request !== revision) return;
      entries = [...rows.values()].filter((entry) => reviewLabels(entry).length > 0);
      category.disabled = false;
      render();
    } catch {
      if (request !== revision) return;
      status.textContent = "Could not load this catalog region.";
      results.append(actionButton("Retry region", changeRegion));
    }
  }

  // No region is fetched until a person chooses one from the disclosure.
  region.addEventListener("change", changeRegion);
  category.addEventListener("change", () => { page = 0; render(); });
}
