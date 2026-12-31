"use strict";

// Preserve previously shared links such as paper-ii.html#p34.
function followPageBookmark() {
  const article = document.querySelector("a[data-article]");
  if (article && /^#p[1-9][0-9]*$/.test(location.hash))
    location.replace(article.href + location.hash);
}

function enableExplorer() {
  const input = document.querySelector("#query");
  if (!input) return;
  const sections = Array.from(document.querySelectorAll(".source"));
  const overview = document.getElementById("overview");
  const groups = Array.from(document.querySelectorAll(".nav-group"), node => ({
    node, book: node.dataset.book, topic: node.dataset.topic.toLowerCase(),
    module: node.querySelector(".module").getAttribute("href").slice(1).toLowerCase(),
    links: Array.from(node.querySelectorAll("[data-full]")),
  }));
  const switches = Array.from(document.querySelectorAll("[data-filter]"));
  let paper = "All";
  function filter() {
    const words = input.value.toLowerCase().trim().split(/\s+/);
    let shown = 0, modules = 0;
    for (const group of groups) {
      let count = 0;
      const inPaper = paper === "All" || paper === group.book;
      for (const a of group.links) {
        const label = group.module + " " + group.topic + " " + a.dataset.full.toLowerCase();
        a.hidden = !inPaper || !words.every(word => label.includes(word));
        if (!a.hidden) count++;
      }
      const definitionMatch = !group.links.length && inPaper &&
        words.every(word => (group.module + " " + group.topic).includes(word));
      group.node.hidden = count === 0 && !definitionMatch;
      if (!group.node.hidden) modules++;
      shown += count;
    }
    document.getElementById("count").textContent = modules === 0
      ? "No matches. Try another term or select All."
      : shown + (shown === 1 ? " result in " : " results in ") + modules + (modules === 1 ? " module" : " modules");
    switches.forEach(btn => btn.setAttribute("aria-pressed", String(btn.dataset.filter === paper)));
    document.querySelector(".proof-grid aside").scrollTop = 0;
    document.getElementById("declarations").scrollTop = 0;
  }
  function navigate() {
    let target = null;
    try { target = document.getElementById(decodeURIComponent(location.hash.slice(1))); }
    catch { target = null; }
    const selected = target?.closest(".source");
    overview.hidden = Boolean(selected);
    sections.forEach(section => { section.hidden = section !== selected; });
    let current = null;
    for (const a of document.querySelectorAll("#declarations a")) {
      if (selected && a.getAttribute("href") === "#" + target.id) {
        a.setAttribute("aria-current", "location");
        current = a;
      } else a.removeAttribute("aria-current");
    }
    if (current && !current.hidden) {
      const rail = window.matchMedia("(max-width: 765px)").matches
        ? document.getElementById("declarations") : document.querySelector(".proof-grid aside");
      const box = rail.getBoundingClientRect();
      const pos = current.getBoundingClientRect();
      const pad = rail.id === "declarations" ? 0 : document.querySelector(".search-panel").offsetHeight;
      if (pos.top < box.top + pad || pos.bottom > box.bottom)
        rail.scrollTop += pos.top - box.top - pad - (box.height - pad) / 3;
    }
    if (selected || target === overview) {
      const dest = selected && target !== selected ? target : (selected || overview);
      requestAnimationFrame(() => {
        const position = dest.getBoundingClientRect().top + window.scrollY;
        const pad = dest === selected || dest === overview ? 18 : 88;
        window.scrollTo({ top: Math.max(0, position - pad) });
      });
    }
  }
  switches.forEach(btn => btn.addEventListener("click", () => { paper = btn.dataset.filter; filter(); }));
  input.addEventListener("input", filter);
  input.addEventListener("keydown", event => {
    if (event.key === "Enter") {
      const first = document.querySelector(".nav-group:not([hidden]) [data-full]:not([hidden])");
      if (first) first.click();
    }
  });
  window.addEventListener("hashchange", navigate);
  filter();
  navigate();
}

followPageBookmark();
window.addEventListener("hashchange", followPageBookmark);
enableExplorer();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=b36ccb258f7b'
  js.src = 'guide/evolvion.js?v=b36ccb258f7b'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
