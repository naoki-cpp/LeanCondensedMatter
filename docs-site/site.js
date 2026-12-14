const roadmap = new URLSearchParams(location.search).get("view") === "roadmap";
document.getElementById(roadmap ? "roadmap-link" : "explorer-link").setAttribute("aria-current", "page");

if (roadmap) {
  document.title = "Roadmap · LeanCondensedMatter";
  const main = document.querySelector("main");
  main.id = "roadmap";
  main.className = "roadmap";
  main.tabIndex = -1;
  const skip = document.querySelector(".skip-link");
  skip.href = "#roadmap";
  skip.textContent = "Skip to roadmap";
  const title = document.createElement("h2");
  title.textContent = "Roadmap";
  main.replaceChildren(title);
  const { roadmapSection } = await import("./roadmap.js");
  main.append(roadmapSection());
} else {
  await import("./graph.js");
  await import("./pinch-zoom.js");
}
