/* Prevent FOUC before first paint while staying 100% strict-CSP compliant (no inline <script>). */
(function () {
  "use strict";
  try {
    var saved = window.localStorage.getItem("taut_color_scheme");
    if (saved === "light" || saved === "dark") {
      var meta = document.querySelector('meta[name="color-scheme"]');
      if (meta) meta.setAttribute("content", saved);
      document.documentElement.dataset.theme = saved;
      var tc = document.querySelector('meta[name="theme-color"]');
      if (tc) tc.setAttribute("content", saved === "dark" ? "#141713" : "#f8f7f3");
    }
  } catch (_) {
    /* Storage unavailable — fall back cleanly to system color-scheme. */
  }
})();
