export function createExplorerComposition(ui) {
  let page;
  let revision = 0;
  let overviewView;
  const graphPanel = ui.graph.closest(".graph-panel");

  function mount(tabSlot, controlsSlot, searchSlot = ui.controls) {
    if (ui.tabs.parentElement !== tabSlot) tabSlot.prepend(ui.tabs);
    if (ui.controls.parentElement !== controlsSlot) controlsSlot.append(ui.controls);
    if (ui.searchForm.parentElement !== searchSlot) searchSlot.prepend(ui.searchForm);
    ui.controlsHome.hidden = controlsSlot !== ui.controlsHome;
  }

  function replaceOverview(...content) {
    disposeOverview();
    const focused = document.activeElement;
    ui.overview.replaceChildren(...content);
    mountOverview();
    if (focused?.isConnected && document.activeElement === document.body) {
      focused.focus({ preventScroll: true });
    }
  }

  function disposeOverview() {
    overviewView?.dispose();
    overviewView = null;
  }

  function mountOverview() {
    mount(ui.overview.querySelector(".map-tabs-slot") ?? ui.controlsHome,
      ui.overview.querySelector(".map-controls-slot") ?? ui.controlsHome,
      ui.overview.querySelector(".map-search-slot") ?? ui.controls);
  }

  return {
    show(nextPage, graphTitle, focusTarget) {
      revision += 1;
      const initial = page === undefined;
      page = nextPage;
      const imports = page === "imports";
      const overview = page === "overview";
      if (!overview) disposeOverview();
      const selectedTab = imports ? ui.moduleImportsLink : ui.overviewLink;
      const focused = focusTarget ?? (ui.tabs.contains(document.activeElement) ? selectedTab : null);
      for (const tab of [ui.overviewLink, ui.moduleImportsLink]) {
        tab.setAttribute("aria-selected", String(tab === selectedTab));
        tab.tabIndex = tab === selectedTab ? 0 : -1;
      }
      const panel = imports ? ui.importsPanel : ui.declarationsPanel;
      if (ui.appShell.parentElement !== panel) panel.append(ui.appShell);
      ui.declarationsPanel.hidden = imports;
      ui.importsPanel.hidden = !imports;
      for (const className of ["svg-map-panel", "explorer-map-theme", "explorer-map-frame"]) {
        graphPanel.classList.toggle(className, !overview);
      }
      const { header, heading, status, tabs } = ui.graphMapHeader;
      header.hidden = overview;
      ui.graphMapControls.hidden = overview;
      ui.backToMap.hidden = overview || imports;
      if (!overview) {
        heading.textContent = graphTitle;
        if (ui.graphStatus.parentElement !== status) status.append(ui.graphStatus);
        mount(tabs, ui.graphMapControls, ui.graphMapSearch);
      } else if (!initial) {
        mountOverview();
      }
      ui.overview.hidden = !overview;
      ui.viewport.hidden = overview;
      ui.graphToolbar.hidden = overview;
      if (focused && document.activeElement === document.body) focused.focus({ preventScroll: true });
    },
    async renderOverview({ render, unavailable, failed, mounted, transition }) {
      const request = ++revision;
      try {
        const build = await render();
        if (request !== revision || page !== "overview") return;
        if (!build) unavailable();
        else {
          const animate = transition?.capture();
          const frame = overviewView?.frame;
          const previous = overviewView?.currentView?.();
          const canvas = previous?.moduleName && frame?.surface.querySelector("canvas");
          const view = build(frame);
          if (frame && frame === view.frame) disposeOverview();
          else replaceOverview(...view.nodes);
          overviewView = view;
          view.mount(previous, canvas);
          animate?.(ui.overview);
          mounted?.();
        }
      } catch (error) {
        if (request !== revision || page !== "overview") return;
        failed(error);
      }
    },
    currentView: () => overviewView?.currentView?.(),
    replaceOverview,
  };
}
