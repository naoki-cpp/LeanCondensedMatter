import { sitePage } from "./site-page.js";

const page = sitePage(location);
document.getElementById(page + "-link").setAttribute("aria-current", "page");
const main = document.querySelector("main");
if (page !== "explorer") {
  main.id = page;
  main.className = page;
  main.tabIndex = -1;
  const skip = document.querySelector(".skip-link");
  skip.href = "#" + page;
  skip.textContent = "Skip to " + page;
  // Fragment navigation would add a history entry without the roadmap's return state.
  if (page === "roadmap") skip.addEventListener("click", event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey || event.button !== 0) return;
    event.preventDefault();
    main.focus({ preventScroll: true });
    main.scrollIntoView();
  });
}

if (page === "home") {
  main.replaceChildren(document.getElementById("home-page").content);
  const { renderHome } = await import("./home.js");
  renderHome(main);
} else if (page === "roadmap") {
  document.title = "Roadmap · LeanCondensedMatter";
  const title = document.createElement("h2");
  title.textContent = "Roadmap";
  main.replaceChildren(title);
  const { roadmapSection } = await import("./roadmap.js");
  main.append(roadmapSection());
} else {
  document.title = "LeanCondensedMatter Explorer";
  main.hidden = false;
  await import("./graph.js");
  await import("./pinch-zoom.js");
}
main.hidden = false;
