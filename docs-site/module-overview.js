const REPOSITORY_ROOT_URL = "https://raw.githubusercontent.com/naoki-cpp/LeanCondensedMatter/main";
const SOURCE_ROOT_URL = `${REPOSITORY_ROOT_URL}/${PROJECT_NAME}`;

import { buildDeclarationHierarchy, modulePath, PROJECT_NAME } from "./declaration-hierarchy.js";
import { createDeclarationVisibility } from "./declaration-visibility.js";
import { renderResearchMap } from "./research-map.js";

function element(tag, className = "", text = "") {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text) node.textContent = text;
  return node;
}

function moduleSourceUrl(moduleName) {
  if (moduleName === PROJECT_NAME) return `${REPOSITORY_ROOT_URL}/${PROJECT_NAME}.lean`;
  return `${SOURCE_ROOT_URL}/${modulePath(moduleName).join("/")}.lean`;
}

function extractModuleDescription(source) {
  const match = source.match(/\/-!\s*([\s\S]*?)\s*-\//);
  if (!match) return "";

  const paragraphs = match[1]
    .split(/\n\s*\n/)
    .map((block) => block.trim())
    .filter(Boolean);
  const description = paragraphs.find((block) => !block.startsWith("#"));
  if (!description) return "";

  return description
    .split("\n")
    .map((line) => line.trim())
    .filter(Boolean)
    .join(" ")
    .replace(/`([^`]+)`/g, "$1");
}

function summaryChip(text) {
  return element("span", "summary-chip", text);
}

export function createModuleOverview({ catalog, modules = [], onOpenDeclaration, onMapStateChange, onMapBack,
  visibleDeclarations = () => createDeclarationVisibility(catalog), onReturnToOverview }) {
  const moduleDescriptionPromises = new Map();

  const tree = buildDeclarationHierarchy(catalog, modules);

  function loadModuleDescription(moduleName) {
    const canonicalName = modulePath(moduleName).join(".") || PROJECT_NAME;
    if (!moduleDescriptionPromises.has(canonicalName)) {
      const descriptionPromise = fetch(moduleSourceUrl(canonicalName), { cache: "no-store" })
        .then((response) => (response.ok ? response.text() : ""))
        .then(extractModuleDescription)
        .catch(() => "");
      moduleDescriptionPromises.set(canonicalName, descriptionPromise);
    }
    return moduleDescriptionPromises.get(canonicalName);
  }

  function renderBreadcrumb(path, browse) {
    const breadcrumb = element("nav", "module-breadcrumb");
    breadcrumb.setAttribute("aria-label", "Module hierarchy");

    const project = element("button", "module-crumb", PROJECT_NAME);
    project.type = "button";
    project.disabled = path.length === 0;
    project.addEventListener("click", () => browse(PROJECT_NAME));
    breadcrumb.append(project);

    if (!path.length) breadcrumb.hidden = true;
    const parents = path.slice(0, -1).map((segment, index) => {
      const crumb = element("button", "module-crumb", segment);
      crumb.type = "button";
      crumb.addEventListener("click", () => browse(path.slice(0, index + 1).join(".")));
      return [element("span", "module-crumb-separator", "/"), crumb];
    });
    if (parents.length > 2) {
      const middle = parents.splice(0, parents.length - 1).flat();
      const expand = element("button", "module-crumb", "…");
      expand.type = "button";
      expand.setAttribute("aria-label", "Show all parent modules");
      expand.addEventListener("click", () => {
        expand.replaceWith(...middle);
        middle[1].focus();
      });
      breadcrumb.append(expand);
    }
    breadcrumb.append(...parents.flat());
    return breadcrumb;
  }

  async function prepare(moduleName, selectedName) {
    if (!tree.find(moduleName)) return null;
    return (frame) => buildContent(moduleName, selectedName, frame);
  }

  function buildContent(moduleName, selectedName, frame) {
    const breadcrumb = element("div", "");

    const header = element("div", "overview-header module-overview-header");
    const descriptionField = element("p", "module-description module-header-description");
    descriptionField.hidden = true;
    header.append(descriptionField);
    const summary = element("div", "overview-summary");
    const visibleTree = visibleDeclarations().mapHierarchy();
    function showSummary(current, counts) {
      const chips = [summaryChip(`Definitions ${counts.definitions}`),
        summaryChip(`Theorems ${counts.theorems}`), summaryChip(`Total ${counts.total}`)];
      if (counts.generated) chips.push(summaryChip(`Generated ${counts.generated}`));
      chips.push(summaryChip(`${current.moduleCount} module${current.moduleCount === 1 ? "" : "s"}`),
        summaryChip(`${current.children.size} direct submodule${current.children.size === 1 ? "" : "s"}`));
      summary.replaceChildren(...chips);
    }
    header.append(summary);
    let descriptionRequest = 0;
    function updateMapHeader(moduleName, browseMap) {
      const request = ++descriptionRequest;
      const visible = visibleTree.find(moduleName ?? PROJECT_NAME);
      const current = visible ?? tree.find(moduleName);
      breadcrumb.replaceChildren(renderBreadcrumb(modulePath(current.fullName), browseMap));
      showSummary(tree.find(current.fullName), visible?.visibleCounts ?? { definitions: 0, theorems: 0, total: 0 });
      descriptionField.hidden = true;
      loadModuleDescription(current.fullName).then((text) => {
        if (request !== descriptionRequest) return;
        descriptionField.textContent = text;
        descriptionField.hidden = !text;
      });
    }
    const map = renderResearchMap(visibleTree, {
      frame, onOpenDeclaration, onRegionChange: updateMapHeader, breadcrumb, header, catalog,
      onReturnToOverview, selectedName, initialModule: moduleName, onMapStateChange, onMapBack,
    });
    return {
      frame: map.frame, currentView: map.currentView,
      nodes: [map.element],
      mount: map.mount,
      dispose() {
        descriptionRequest += 1;
        map.dispose();
      },
    };
  }

  return {
    hasModule(moduleName) {
      return tree.find(moduleName) !== null;
    },
    hasDeclaration(name) {
      return catalog.some((entry) => entry.name === name);
    },
    prepare,
  };
}
