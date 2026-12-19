import { element } from "./ui-elements.js";

export function createMapHeader(title = "", header = document.createElement("header")) {
  const row = element("div", "map-heading-row");
  const heading = element("h2", "research-map-title", title);
  heading.tabIndex = -1;
  const tabs = element("div", "map-tabs-slot");
  const status = element("p", "research-map-declaration-count");
  row.append(heading, tabs);
  header.append(row, status);
  return { header, heading, status, tabs };
}

export function addMapSearchSlot(toolbar) {
  toolbar.classList.add("map-toolbar");
  const search = element("div", "map-search-slot");
  toolbar.prepend(search);
  return search;
}
