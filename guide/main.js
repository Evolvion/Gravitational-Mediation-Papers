"use strict";

function enableReader() {
  let view = document.querySelector("iframe[data-pdf]");
  if (!view) return;
  const pages = Number(view.dataset.pages);
  const inline = navigator.pdfViewerEnabled !== false;
  document.querySelector(".fallback").hidden = inline;
  view.hidden = !inline;
  const links = Array.from(document.querySelectorAll(".read-grid [data-page]"));
  const toc = document.querySelector(".toc");
  const headings = Array.from(toc.querySelectorAll("a[data-page]"));
  let requested = null;
  function update() {
    const n = Number(/^#p(\d+)$/.exec(location.hash)?.[1] || 1);
    const page = n >= 1 && n <= pages ? n : 1;
    const url = view.dataset.pdf + "#page=" + page;
    // A native PDF viewer may ignore a new fragment on an existing frame.
    // Start a fresh document for each bookmark jump, even on the same page.
    if (inline) {
      const replacement = view.cloneNode(false);
      replacement.setAttribute("src", view.dataset.pdf + "#navpanes=0&page=" + page);
      view.replaceWith(replacement);
      view = replacement;
    }
    document.querySelectorAll("[data-direct]").forEach(a => a.setAttribute("href", url));
    document.querySelector("#jump").textContent = "Jump to page " + page + " of " + pages;
    // Distinct headings can start on one page. Prefer the actual selection,
    // then a section heading. Proof links can also land between headings.
    const exact = headings.filter(a => Number(a.dataset.page) === page);
    const selected = (exact.includes(requested) && requested) ||
      exact.find(a => a.classList.contains("level0")) || exact[0] ||
      headings.filter(a => Number(a.dataset.page) < page).pop();
    requested = null;
    for (const link of links) {
      const shortcut = link.closest(".shortcuts") && Number(link.dataset.page) === page;
      if (link === selected || shortcut) link.setAttribute("aria-current", "location");
      else link.removeAttribute("aria-current");
    }
    if (selected) {
      const rail = toc.getBoundingClientRect();
      const entry = selected.getBoundingClientRect();
      if (entry.top < rail.top || entry.bottom > rail.bottom) {
        toc.scrollTop += entry.top - rail.top - rail.height / 4;
      }
    }
  }
  window.addEventListener("hashchange", update);
  for (const link of links) {
    link.addEventListener("click", event => {
      if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
      requested = link;
      if (link.hash === location.hash) {
        event.preventDefault();
        update();
      }
      if (matchMedia("(max-width: 765px)").matches) {
        document.querySelector(".viewer").scrollIntoView({ block: "start" });
      }
    });
  }
  update();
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

enableReader();
enableExplorer();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=9366937f7e2d'
  js.src = 'guide/evolvion.js?v=9366937f7e2d'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
