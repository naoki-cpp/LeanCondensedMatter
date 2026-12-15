export function sitePage({ search, hash }) {
  const params = new URLSearchParams(search);
  const view = params.get("view");
  if (view === "roadmap") return "roadmap";
  if (view === "imports" || view === "explorer" || (hash && hash !== "#home")) return "explorer";
  return ["browse", "module", "declaration", "direction", "depth"].some(key => params.has(key))
    ? "explorer" : "home";
}
