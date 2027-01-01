/* Shared Taut site interactions: syntax highlighting, copy buttons, ARIA tabs, filter search, scrollspy */

/* ============================================================================
   Zero-Dependency Syntax Highlighter (Taut, Shell, YAML, PowerShell, TLA+, MIR)
   ============================================================================ */
(function (global) {
  "use strict";

/* BEGIN AUTO-GENERATED:TAUT_LEXER */
  const TAUT_KEYWORDS = new Set([
    "import", "as", "pub", "type", "record", "enum", "trait", "impl",
    "for", "in", "dyn", "fn", "pure", "async", "await", "inout",
    "comptime", "where", "let", "var", "if", "else", "while", "break",
    "continue", "defer", "unsafe", "extern", "union", "const", "match", "return",
    "assert", "true", "false", "alias", "discard", "requires", "ensures", "decreases",
    "invariant", "ghost", "macro", "attr", "quote", "unquote", "unquote_ident", "pack_bits",
    "forall", "exists", "old", "self", "result", "phase", "select", "io"
  ]);

  const TAUT_BUILTIN_TYPES = new Set([
    "int", "i8", "i16", "i32", "i64", "isize",
    "u8", "byte", "u16", "u32", "u64", "usize",
    "float", "f16", "bf16", "f32", "f64", "bool",
    "char", "Nat", "Int", "Rat", "Real", "Prop",
    "Float32x4", "Float32x8", "Float64x4", "Int32x4", "Int64x4", "UInt8x16",
    "Text", "Bytes", "Unit", "Any", "Self", "List",
    "Map", "Set", "OrderedMap", "OrderedSet", "Deque", "Heap",
    "Store", "Handle", "CyclicGraph", "Option", "Result", "Future",
    "AsyncIterator", "Matrix", "Tensor", "StateMachine", "Ptr", "MutPtr",
    "CVoid"
  ]);
/* END AUTO-GENERATED:TAUT_LEXER */

  const TAUT_EXTRA_FORMAL_KW = new Set(["proof", "by", "exact"]);

  const TLA_KEYWORDS = new Set([
    "MODULE", "EXTENDS", "VARIABLES", "VARIABLE", "CONSTANTS", "CONSTANT",
    "INIT", "NEXT", "INVARIANT", "UNCHANGED", "TRUE", "FALSE", "IF", "THEN",
    "ELSE", "LET", "IN", "CASE", "OTHER", "CHOOSE", "DOMAIN", "SUBSET", "UNION"
  ]);

  const SHELL_CMDS = new Set([
    "taut", "cargo", "git", "curl", "brew", "sudo", "apt-get", "dpkg",
    "winget", "cd", "export", "sh", "bash", "irm", "iex", "python3"
  ]);

  const PYTHON_KEYWORDS = new Set([
    "import", "from", "as", "def", "class", "return", "for", "in", "while",
    "if", "elif", "else", "with", "try", "except", "finally", "raise",
    "pass", "break", "continue", "and", "or", "not", "is", "lambda",
    "True", "False", "None", "assert", "yield", "async", "await"
  ]);

  function escHtml(s) {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;");
  }

  function span(cls, text) {
    return `<span class="${cls}">${escHtml(text)}</span>`;
  }

  function highlightTaut(code) {
    let out = "";
    let i = 0;
    const n = code.length;
    let expectFnName = false;

    while (i < n) {
      const ch = code[i];
      const next = i + 1 < n ? code[i + 1] : "";

      // Line comment // ...
      if (ch === "/" && next === "/") {
        let j = i + 2;
        while (j < n && code[j] !== "\n") j += 1;
        out += span("hl-cm", code.slice(i, j));
        i = j;
        continue;
      }

      // Block comment /* ... */
      if (ch === "/" && next === "*") {
        let j = i + 2;
        while (j + 1 < n && !(code[j] === "*" && code[j + 1] === "/")) j += 1;
        j = Math.min(n, j + 2);
        out += span("hl-cm", code.slice(i, j));
        i = j;
        continue;
      }

      // String literal "..."
      if (ch === '"') {
        let j = i + 1;
        while (j < n && code[j] !== '"') {
          if (code[j] === "\\" && j + 1 < n) j += 2;
          else j += 1;
        }
        if (j < n) j += 1;
        out += span("hl-str", code.slice(i, j));
        i = j;
        expectFnName = false;
        continue;
      }

      // Attribute @name, dotted @domain.name, or schema version @v1
      if (ch === "@" && i + 1 < n && /[A-Za-z_]/.test(code[i + 1])) {
        let j = i + 1;
        while (j < n && /[A-Za-z0-9_]/.test(code[j])) j += 1;
        while (j + 1 < n && code[j] === "." && /[A-Za-z_]/.test(code[j + 1])) {
          j += 1;
          while (j < n && /[A-Za-z0-9_]/.test(code[j])) j += 1;
        }
        out += span("hl-attr", code.slice(i, j));
        i = j;
        expectFnName = false;
        continue;
      }

      // Numbers (hex, float, int, with optional typed suffixes like f32, u32, i32)
      if (/[0-9]/.test(ch)) {
        let j = i + 1;
        if (ch === "0" && (code[j] === "x" || code[j] === "X")) {
          j += 1;
          while (j < n && /[0-9a-fA-F_]/.test(code[j])) j += 1;
        } else {
          while (j < n && /[0-9_]/.test(code[j])) j += 1;
          if (j < n && code[j] === "." && j + 1 < n && /[0-9]/.test(code[j + 1])) {
            j += 1;
            while (j < n && /[0-9_]/.test(code[j])) j += 1;
          }
          if (j < n && (code[j] === "e" || code[j] === "E")) {
            let ek = j + 1;
            if (ek < n && (code[ek] === "+" || code[ek] === "-")) ek += 1;
            if (ek < n && /[0-9]/.test(code[ek])) {
              j = ek + 1;
              while (j < n && /[0-9_]/.test(code[j])) j += 1;
            }
          }
        }
        const sufMatch = code.slice(j).match(/^(?:bf16|f16|f32|f64|usize|i8|i16|i32|i64|u8|u16|u32|u64)(?![A-Za-z0-9_])/);
        if (sufMatch) j += sufMatch[0].length;
        out += span("hl-num", code.slice(i, j));
        i = j;
        expectFnName = false;
        continue;
      }

      // Identifiers, keywords, types, functions
      if (/[A-Za-z_]/.test(ch)) {
        let j = i + 1;
        while (j < n && /[A-Za-z0-9_]/.test(code[j])) j += 1;
        const word = code.slice(i, j);
        // Peek next non-space char to detect function calls
        let k = j;
        while (k < n && code[k] === " ") k += 1;
        const isCall = code[k] === "(" || code[k] === "!";

        if (expectFnName) {
          out += span("hl-fn", word);
          expectFnName = false;
        } else if (TAUT_KEYWORDS.has(word) || TAUT_EXTRA_FORMAL_KW.has(word)) {
          out += span("hl-kw", word);
          if (word === "fn" || word === "macro") expectFnName = true;
        } else if (TAUT_BUILTIN_TYPES.has(word) || /^[A-Z][A-Za-z0-9_]*$/.test(word)) {
          out += span("hl-ty", word);
        } else if (isCall) {
          out += span("hl-fn", word);
        } else {
          out += escHtml(word);
        }
        i = j;
        continue;
      }

      // Multi-char operators (3-char first, then 2-char)
      const three = i + 2 < n ? code.slice(i, i + 3) : "";
      if (three === "==>" || three === "..=" || three === "..." || three === "<<=" || three === ">>=") {
        out += span("hl-op", three);
        i += 3;
        continue;
      }
      const two = ch + next;
      if (["=>", "->", "<=", ">=", "==", "!=", "&&", "||", "~>", "as?", "::", "??", "..", "++"].includes(two)) {
        out += span("hl-op", two);
        i += 2;
        continue;
      }

      if (!/\s/.test(ch)) expectFnName = false;
      out += escHtml(ch);
      i += 1;
    }
    return out;
  }

  function highlightShell(code) {
    return code.split("\n").map((line) => {
      const trimmed = line.trimStart();
      if (trimmed.startsWith("#")) return span("hl-cm", line);

      let out = "";
      let i = 0;
      const n = line.length;
      let isCmdStart = true;

      while (i < n) {
        const ch = line[i];
        if (ch === "#" && (i === 0 || /\s/.test(line[i - 1]))) {
          out += span("hl-cm", line.slice(i));
          break;
        }
        if (ch === '"' || ch === "'") {
          let j = i + 1;
          while (j < n && line[j] !== ch) {
            if (ch === '"' && line[j] === "\\" && j + 1 < n) j += 2;
            else j += 1;
          }
          if (j < n) j += 1;
          out += span("hl-str", line.slice(i, j));
          i = j;
          isCmdStart = false;
          continue;
        }
        if (ch === "$") {
          let j = i + 1;
          while (j < n && /[A-Za-z0-9_:{}.]/.test(line[j])) j += 1;
          out += span("hl-var", line.slice(i, j));
          i = j;
          continue;
        }
        if (/[A-Za-z0-9_./-]/.test(ch)) {
          let j = i;
          while (j < n && /[A-Za-z0-9_./:=+-]/.test(line[j])) j += 1;
          const tok = line.slice(i, j);
          if (tok.startsWith("-")) {
            out += span("hl-attr", tok);
          } else if (tok.includes("=") && /^[A-Za-z_][A-Za-z0-9_]*=/.test(tok)) {
            const eq = tok.indexOf("=");
            out += span("hl-var", tok.slice(0, eq)) + "=" + span("hl-str", tok.slice(eq + 1));
          } else if (isCmdStart && (SHELL_CMDS.has(tok) || tok.endsWith("/taut"))) {
            out += span("hl-fn", tok);
            isCmdStart = false;
          } else {
            out += escHtml(tok);
            isCmdStart = false;
          }
          i = j;
          continue;
        }
        if (ch === "|" || ch === "&" || ch === ";") {
          out += span("hl-op", ch);
          isCmdStart = true;
        } else {
          out += escHtml(ch);
        }
        i += 1;
      }
      return out;
    }).join("\n");
  }

  function highlightYaml(code) {
    return code.split("\n").map((line) => {
      const mComment = line.match(/^(\s*)(#.*)$/);
      if (mComment) return escHtml(mComment[1]) + span("hl-cm", mComment[2]);
      const mKv = line.match(/^(\s*-?\s*)([A-Za-z0-9_.-]+)(:)(\s*)(.*)$/);
      if (!mKv) return escHtml(line);
      const [, indent, key, colon, space, rest] = mKv;
      let valHtml = escHtml(rest);
      if (/^["'].*["']$/.test(rest)) valHtml = span("hl-str", rest);
      else if (/^(true|false|null)$/i.test(rest)) valHtml = span("hl-kw", rest);
      else if (/^[0-9.]+$/.test(rest)) valHtml = span("hl-num", rest);
      else if (rest.includes("#")) {
        const idx = rest.indexOf(" #");
        if (idx >= 0) valHtml = escHtml(rest.slice(0, idx)) + span("hl-cm", rest.slice(idx));
      }
      return escHtml(indent) + span("hl-fn", key) + span("hl-op", colon) + escHtml(space) + valHtml;
    }).join("\n");
  }

  function highlightTla(code) {
    return code.split("\n").map((line) => {
      const trimmed = line.trimStart();
      if (trimmed.startsWith("\\*")) return span("hl-cm", line);
      if (/^----\s+MODULE\b|^====$/.test(trimmed)) return span("hl-attr", line);
      return line.replace(/(\b[A-Z_][A-Z0-9_]*\b|\/\\|\\\/|=>|==|\b[0-9]+\b)/g, (tok) => {
        if (TLA_KEYWORDS.has(tok)) return span("hl-kw", tok);
        if (/^[0-9]+$/.test(tok)) return span("hl-num", tok);
        if (tok === "/\\" || tok === "\\/" || tok === "=>" || tok === "==") return span("hl-op", tok);
        return escHtml(tok);
      });
    }).join("\n");
  }

  function highlightPython(code) {
    let out = "";
    let i = 0;
    const n = code.length;
    let expectDefName = false;

    while (i < n) {
      const ch = code[i];
      if (ch === "#") {
        let j = i + 1;
        while (j < n && code[j] !== "\n") j += 1;
        out += span("hl-cm", code.slice(i, j));
        i = j;
        continue;
      }
      if (ch === '"' || ch === "'") {
        let j = i + 1;
        while (j < n && code[j] !== ch) {
          if (code[j] === "\\" && j + 1 < n) j += 2;
          else j += 1;
        }
        if (j < n) j += 1;
        out += span("hl-str", code.slice(i, j));
        i = j;
        expectDefName = false;
        continue;
      }
      if (ch === "@" && i + 1 < n && /[A-Za-z_]/.test(code[i + 1])) {
        let j = i + 1;
        while (j < n && /[A-Za-z0-9_.]/.test(code[j])) j += 1;
        out += span("hl-attr", code.slice(i, j));
        i = j;
        expectDefName = false;
        continue;
      }
      if (/[0-9]/.test(ch)) {
        let j = i + 1;
        while (j < n && /[0-9_.]/.test(code[j])) j += 1;
        out += span("hl-num", code.slice(i, j));
        i = j;
        expectDefName = false;
        continue;
      }
      if (/[A-Za-z_]/.test(ch)) {
        let j = i + 1;
        while (j < n && /[A-Za-z0-9_]/.test(code[j])) j += 1;
        const word = code.slice(i, j);
        let k = j;
        while (k < n && code[k] === " ") k += 1;
        const isCall = code[k] === "(";
        if (expectDefName) {
          out += span("hl-fn", word);
          expectDefName = false;
        } else if (PYTHON_KEYWORDS.has(word)) {
          out += span("hl-kw", word);
          if (word === "def" || word === "class") expectDefName = true;
        } else if (/^[A-Z][A-Za-z0-9_]*$/.test(word)) {
          out += span("hl-ty", word);
        } else if (isCall) {
          out += span("hl-fn", word);
        } else {
          out += escHtml(word);
        }
        i = j;
        continue;
      }
      if (!/\s/.test(ch)) expectDefName = false;
      out += escHtml(ch);
      i += 1;
    }
    return out;
  }

  function highlightMir(code) {
    return code.split("\n").map((line) => {
      const trimmed = line.trimStart();
      if (trimmed.startsWith("//") || trimmed.startsWith(";")) return span("hl-cm", line);
      return escHtml(line)
        .replace(/\b(fn|bb[0-9]+|jump|branch|return|unreachable|const_int|const_bool|const_float|const_text|load_local|store_local|call|method_call|alloc_record|field_load|field_store|binop|unary)\b/g, '<span class="hl-kw">$1</span>')
        .replace(/(%[0-9]+|\$[A-Za-z_][A-Za-z0-9_]*)/g, '<span class="hl-var">$1</span>')
        .replace(/\b(Int|Bool|Float|Text|Unit|Any)\b/g, '<span class="hl-ty">$1</span>');
    }).join("\n");
  }

  function detectLang(code, el) {
    const explicit = (el && (el.dataset.lang || (el.parentElement && el.parentElement.dataset.lang))) || "";
    if (explicit) return explicit.toLowerCase();
    const t = code.trim();
    if (/^(steps:|name:|on:|jobs:)/m.test(t) && /^\s+-\s+uses:/m.test(t)) return "yaml";
    if (/^(curl |irm |git |cargo |brew |sudo |taut |\.\/target\/|\$env:|#\s*(macOS|Ubuntu|Homebrew|WinGet|Linux|Optional))/m.test(t)) return "shell";
    return "taut";
  }

  function highlight(code, lang) {
    switch ((lang || "taut").toLowerCase()) {
      case "shell":
      case "bash":
      case "sh":
      case "powershell":
      case "ps1":
        return highlightShell(code);
      case "yaml":
      case "yml":
        return highlightYaml(code);
      case "tla":
        return highlightTla(code);
      case "python":
      case "py":
        return highlightPython(code);
      case "mir":
        return highlightMir(code);
      case "none":
      case "plain":
        return escHtml(code);
      default:
        return highlightTaut(code);
    }
  }

  global.TautHighlight = { highlight, detectLang, escHtml };
})(window);

/* Auto-highlight all static <pre><code> blocks across the site */
document.querySelectorAll("pre > code").forEach((codeEl) => {
  if (codeEl.dataset.noHighlight !== undefined || codeEl.id === "hero-code") return;
  if (codeEl.querySelector("span")) return;
  const raw = codeEl.textContent || "";
  if (!raw.trim()) return;
  const lang = window.TautHighlight.detectLang(raw, codeEl);
  codeEl.innerHTML = window.TautHighlight.highlight(raw, lang);
});

/* Copy buttons (code.textContent preserves exact plain source even when highlighted) */
document.querySelectorAll("[data-copy]").forEach((button) => {
  const code = document.getElementById(button.dataset.copy);
  if (!code) return;

  const label = button.textContent;
  let reset;
  button.hidden = false;
  button.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(code.textContent);
      button.textContent = "Copied";
    } catch {
      const selection = window.getSelection();
      const range = document.createRange();
      range.selectNodeContents(code);
      selection.removeAllRanges();
      selection.addRange(range);
      button.textContent = "Selected";
    }
    clearTimeout(reset);
    reset = setTimeout(() => { button.textContent = label; }, 1800);
  });
});

/* Accessible ARIA Tabs with roving tabindex, hidden="until-found" & beforematch support */
document.querySelectorAll("[data-tabs]").forEach((shell) => {
  const tabs = Array.from(shell.querySelectorAll(':scope > [role="tablist"] [role="tab"], :scope > .tab-bar [role="tab"], :scope > .demo-tabs [role="tab"]'));
  if (!tabs.length) return;

  function panelFor(tab) {
    const ctrl = tab.getAttribute("aria-controls");
    if (ctrl) return document.getElementById(ctrl);
    if (tab.id) return shell.querySelector(`[role="tabpanel"][aria-labelledby="${tab.id}"]`);
    return null;
  }

  function activate(targetTab, focus) {
    tabs.forEach((tab) => {
      const active = tab === targetTab;
      tab.setAttribute("aria-selected", String(active));
      tab.tabIndex = active ? 0 : -1;
      const panel = panelFor(tab);
      if (panel) {
        if (active) {
          panel.hidden = false;
        } else {
          panel.setAttribute("hidden", "until-found");
        }
      }
    });
    if (focus) {
      targetTab.focus();
      if (typeof targetTab.scrollIntoView === "function") {
        targetTab.scrollIntoView({ block: "nearest", inline: "nearest" });
      }
    }
  }

  tabs.forEach((tab, idx) => {
    const panel = panelFor(tab);
    if (panel) {
      panel.addEventListener("beforematch", () => activate(tab, false));
    }
    tab.addEventListener("click", () => activate(tab, false));
    tab.addEventListener("keydown", (e) => {
      let next = null;
      if (e.key === "ArrowRight") next = (idx + 1) % tabs.length;
      else if (e.key === "ArrowLeft") next = (idx - 1 + tabs.length) % tabs.length;
      else if (e.key === "Home") next = 0;
      else if (e.key === "End") next = tabs.length - 1;
      if (next !== null) {
        e.preventDefault();
        activate(tabs[next], true);
      }
    });
  });
});

/* Client-side search & category filter for Stdlib / References / Cookbook */
document.querySelectorAll("[data-filter-root]").forEach((root) => {
  const input = root.querySelector("[data-filter-input]");
  const chips = Array.from(root.querySelectorAll("[data-filter-chip]"));
  const items = Array.from(root.querySelectorAll("[data-filter-item]"));
  const counter = root.querySelector("[data-filter-count]");
  let activeCat = "all";

  function apply() {
    const q = (input ? input.value : "").trim().toLowerCase();
    let shown = 0;
    items.forEach((el) => {
      const cat = (el.dataset.category || "").toLowerCase();
      const hay = (el.dataset.search || el.textContent || "").toLowerCase();
      const matchCat = activeCat === "all" || cat.split(/\s+/).includes(activeCat);
      const matchQ = !q || hay.includes(q);
      const visible = matchCat && matchQ;
      el.hidden = !visible;
      if (visible) shown += 1;
    });
    if (counter) {
      counter.textContent = `${shown} of ${items.length} shown`;
    }
  }

  if (input) input.addEventListener("input", apply);
  chips.forEach((chip) => {
    chip.addEventListener("click", () => {
      activeCat = (chip.dataset.filterChip || "all").toLowerCase();
      chips.forEach((c) => c.setAttribute("aria-pressed", String(c === chip)));
      apply();
    });
  });
  apply();
});

/* Docs sidebar active section scrollspy */
const asideLinks = Array.from(document.querySelectorAll(".guide-aside nav a[href^='#']"));
if (asideLinks.length && "IntersectionObserver" in window) {
  const sections = asideLinks
    .map((a) => ({ a, el: document.querySelector(a.getAttribute("href")) }))
    .filter((x) => x.el);

  const observer = new IntersectionObserver(
    (entries) => {
      for (const entry of entries) {
        if (entry.isIntersecting) {
          sections.forEach(({ a, el }) => a.classList.toggle("is-active", el === entry.target));
        }
      }
    },
    { rootMargin: "-15% 0px -70% 0px", threshold: 0 }
  );
  sections.forEach(({ el }) => observer.observe(el));
}

/* Close mobile popover drawer on link click */
const navDrawer = document.getElementById("site-menu");
if (navDrawer) {
  navDrawer.querySelectorAll("a").forEach((a) => {
    a.addEventListener("click", () => {
      if (typeof navDrawer.hidePopover === "function") {
        try { navDrawer.hidePopover(); } catch {}
      }
    });
  });
}

/* Light / Dark theme toggle (Modern Web Guidance two-state model: system default or opposite literal override) */
(function initThemeToggle() {
  const KEY = "taut_color_scheme";

  function systemScheme() {
    if (typeof window.matchMedia === "function") {
      return window.matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light";
    }
    return "light";
  }

  function storedScheme() {
    try {
      const v = window.localStorage.getItem(KEY);
      if (v === "light" || v === "dark") return v;
    } catch {}
    return null;
  }

  function effectiveScheme() {
    return storedScheme() || systemScheme();
  }

  function ensureColorSchemeMeta() {
    if (typeof document.querySelector !== "function" || typeof document.createElement !== "function") return null;
    let meta = document.querySelector('meta[name="color-scheme"]');
    if (!meta && document.head) {
      meta = document.createElement("meta");
      meta.setAttribute("name", "color-scheme");
      meta.setAttribute("content", "light dark");
      document.head.appendChild(meta);
    }
    return meta;
  }

  function syncThemeUI() {
    const stored = storedScheme();
    const eff = stored || systemScheme();
    const meta = ensureColorSchemeMeta();
    if (meta) meta.setAttribute("content", stored || "light dark");
    if (document.documentElement) {
      if (stored) document.documentElement.dataset.theme = stored;
      else delete document.documentElement.dataset.theme;
    }
    const tc = typeof document.querySelector === "function" ? document.querySelector('meta[name="theme-color"]') : null;
    if (tc) tc.setAttribute("content", eff === "dark" ? "#141713" : "#f8f7f3");

    document.querySelectorAll(".theme-toggle").forEach((btn) => {
      const next = eff === "dark" ? "light" : "dark";
      btn.textContent = eff === "dark" ? "Light" : "Dark";
      btn.setAttribute("aria-label", `Switch to ${next} theme`);
      btn.setAttribute("aria-pressed", String(eff === "dark"));
    });
  }

  function toggleTheme() {
    const eff = effectiveScheme();
    const target = eff === "dark" ? "light" : "dark";
    const sys = systemScheme();
    try {
      if (target === sys) window.localStorage.removeItem(KEY);
      else window.localStorage.setItem(KEY, target);
    } catch {
      const meta = ensureColorSchemeMeta();
      if (meta) meta.setAttribute("content", target);
      if (document.documentElement) document.documentElement.dataset.theme = target;
    }
    syncThemeUI();
  }

  function makeThemeBtn() {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "theme-toggle";
    btn.textContent = "Dark";
    btn.addEventListener("click", toggleTheme);
    return btn;
  }

  if (typeof document.querySelector === "function" && typeof document.createElement === "function") {
    const navList = document.querySelector(".topbar .nav-links");
    if (navList) {
      const li = document.createElement("li");
      li.appendChild(makeThemeBtn());
      navList.appendChild(li);
    }
    const drawerList = document.querySelector(".nav-drawer-list");
    if (drawerList) {
      const li = document.createElement("li");
      li.appendChild(makeThemeBtn());
      drawerList.appendChild(li);
    }
  }

  if (typeof window.addEventListener === "function") {
    window.addEventListener("storage", (e) => {
      if (e.key === KEY) syncThemeUI();
    });
  }
  if (typeof window.matchMedia === "function") {
    const mq = window.matchMedia("(prefers-color-scheme: dark)");
    if (mq && typeof mq.addEventListener === "function") {
      mq.addEventListener("change", syncThemeUI);
    }
  }
  syncThemeUI();
})();

/* Bilingual EN / 中文 language toggle (default EN; Chinese supplementary name: Taut（饕餮）) */
(function initLangToggle() {
  const TEXT_ZH = {
    // Global navigation & footer
    "← Ecosystem": "← 生态主页",
    "Overview": "概览",
    "Docs": "文档中心",
    "Guide": "入门指南",
    "Spec": "语言规范",
    "Language Spec": "语言规范",
    "Cookbook": "实战食谱",
    "Stdlib": "标准库",
    "Standard Library": "标准库",
    "References": "参考手册",
    "AI Demo": "AI 演示",
    "Live AI Demo": "AI 演示",
    "Playground": "演练场",
    "GitHub Repository": "GitHub 仓库",
    "Syntax": "语法速查",
    // Guide headings
    "Getting Started": "快速上手",
    "From zero to verified native binaries": "从零到编译期验证的原生二进制",
    "1. Install Taut": "1. 安装 Taut",
    "2. Automate CI with setup-taut": "2. 使用 setup-taut 接入自动化 CI",
    "3. Your First Verified Program": "3. 你的第一个可验证程序",
    "4. Progressive Verification: 4 Levels": "4. 渐进式形式化验证：4 个层级",
    "5. Executable Model Checking & Erased ghost Fields": "5. 可执行模型检验与零开销擦除 ghost 字段",
    "6. Diagnostics & Counterexample-to-Test": "6. 诊断信息与反例自动生成测试",
    "7. Editor, LSP & Shared Global Cache": "7. 编辑器、LSP 与全局共享缓存",
    "8. Next Steps": "8. 下一步进阶",
    // Cookbook headings
    "Quick Rosetta": "60 秒速查对照",
    "Part I · Everyday": "第一部分 · 日常开发",
    "Part II · Advanced": "第二部分 · 进阶与形式化",
    "Everyday idioms first. Formal & GPU superpowers when you want them.": "先写地道日常代码，按需开启形式化验证与单源 GPU 超能力。",
    "From Python / Go / Rust / TypeScript to Taut (60-Second Rosetta)": "从 Python / Go / Rust / TypeScript 迁移到 Taut（60 秒对照表）",
    "1. Text, F-Strings, Slicing & ReDoS-Proof Regex": "1. 文本、f-string、切片与防 ReDoS 正则",
    "2. Collections: List, Map, Deque & Sorting": "2. 容器集合：List、Map、Deque 与排序",
    "3. Structured Data: Zero-AST JSON Serde & CSV": "3. 结构化数据：零 AST JSON 编解码与 CSV",
    "4. Idiomatic Error Handling (?, ??) & RAII Cleanup (Drop)": "4. 地道错误处理（? / ??）与 RAII 自动清理（Drop）",
    "5. Files, Environment Variables, SHA-256 & HS256 JWT": "5. 文件、环境变量、SHA-256 与 HS256 JWT",
    "6. Concurrency: OS Threads, MPMC Channels & Atomic Counters": "6. 并发：OS 线程、MPMC 通道与原子计数器",
    "7. HTTP/1.1 Server, C10K Sharded Reactors & Zero-Leak @test": "7. HTTP/1.1 服务、C10K 分片反应堆与零泄漏 @test",
    "8. Dependent Record Invariants (Calendar Date)": "8. 依赖记录不变量（日历日期）",
    "9. Business Correctness: Conservation Laws, Scoped assert { ...; P } & Linear Tx/FailedTx": "9. 业务正确性：守恒律、作用域证明与线性事务状态机",
    "10. Code-as-Verification: StateMachine + ghost + Assume-Guarantee DST": "10. 代码即验证：StateMachine + ghost + 确定性仿真",
    "11. Guaranteeing Zero Runtime Coupling with E0703": "11. 用 E0703 静态保证证明代码零运行时耦合",
    "12. Debugging Crash-Loop Liveness: weak_fair vs strong_fair": "12. 排查崩溃循环活性：weak_fair 与 strong_fair",
    "13. Lossless Schema Evolution Lenses": "13. 无损 Schema 演化镜头（@evolve.migration）",
    // Language Spec headings
    "Specification": "语言规范",
    "Complete Language Specification": "Taut（饕餮）完整语言规范",
    "1. Lexical Structure & Modules": "1. 词法结构与模块系统",
    "2. Type System": "2. 类型系统",
    "3. Refinement Types & Function Contracts": "3. 精化类型与函数契约",
    "4. Value Semantics, Perceus RC & In-Place Reuse": "4. 值语义、Perceus 引用计数与原地复用",
    "5. Control Flow & Exhaustive Pattern Matching": "5. 控制流与完备模式匹配",
    "6. Functions, Purity, io[Cap] Effects & Async": "6. 函数、纯度、io[Cap] 能力效应与异步",
    "7. Interfaces, Generics, Comptime & Hygienic quote": "7. 接口（Liskov 契约）、泛型、编译期计算与卫生宏",
    "8. Executable StateMachine & @verify.model_check": "8. 可执行状态机与 @verify.model_check",
    "9. Proof-Only ghost Fields, Non-Interference & Erasure": "9. 仅证明用 ghost 字段、无干扰性与零字节擦除",
    "10. Deadlock-Free @lock.lattice (std.lock), TLA+ & Quint Export": "10. 无死锁锁格 @lock.lattice 与 TLA+/Quint 导出",
    "11. Schema Evolution Lenses (@evolve.*)": "11. Schema 演化镜头（@evolve.*）",
    "12. Single-Source @gpu.kernel, Tile-IR GPU & Polyglot FFI": "12. 单源 @gpu.kernel、Tile-IR GPU 与多语言 FFI",
    // Syntax Quick-Reference headings
    "Syntax quick-reference": "Taut（饕餮）语法速查手册",
    "In this reference": "本页目录",
    "Source notation & lexical grammar": "源码记法与词法文法",
    "Auto-extracted keywords & operators": "自动提取的关键字与运算符",
    "Names and separators": "标识符与分隔符",
    "Numbers, bytes, booleans and units": "数值、字节、布尔与单位字面量",
    "Text and interpolation": "文本与 f-string 插值",
    "Declarations and types": "声明与类型语法",
    "Modules and visibility": "模块与可见性",
    "Constants and type names": "常量与类型别名",
    "Type constructors": "类型构造器",
    "Records, fields and methods": "记录、字段与方法",
    "Enums and payloads": "枚举与负载",
    "Generic parameters and arguments": "泛型参数与实参",
    "Functions, parameters and effects": "函数、参数与效应",
    "Interfaces, supertraits, Self and dynamic dispatch": "接口、超接口、Self 与动态派发",
    "Expressions and control flow": "表达式与控制流",
    "Bindings, assignment and nested mutation": "绑定、赋值与嵌套变更",
    // Stdlib headings
    "Pure-Taut Standard Library": "100% 纯 Taut 标准库",
    "Core Primitives & Interfaces": "核心原语与接口",
    "Value-Semantic Collections & Cyclic Graph": "值语义容器与循环图",
    "Text, Builder & Unicode": "文本、构建器与 Unicode",
    "Math, Numerics, FFT & Linear Algebra": "数学、数值、FFT 与线性代数",
    "Serialization & Compression": "序列化与压缩",
    "Regular Expressions": "正则表达式（防 ReDoS）",
    "Time, Clocks & Durations": "时间、时钟与时长",
    "Deterministic PRNG": "确定性伪随机数",
    "Assertions & Test Harness": "断言与测试框架",
    "Formal Verification Attributes": "形式化验证属性",
    "Deadlock-Free Lock Lattice": "无死锁锁格",
    "Verified Schema Evolution": "可验证 Schema 演化",
    "Memory & Reuse Contracts": "内存与原地复用契约",
    "C-ABI Layout & Linkage": "C-ABI 布局与链接",
    "100% Pure-Taut LLM & MoE Inference": "100% 纯 Taut LLM 与 MoE 推理",
    "Neural Nets, Autograd & GPU Training": "神经网络、自动微分与 GPU 训练",
    "Single-Source GPU & Tensor Runtime": "单源 GPU 与张量运行时",
    // References headings
    "CLI, Diagnostics, Attributes & Architecture": "命令行、诊断错误码、属性与架构文档",
    "1. CLI Subcommands": "1. CLI 子命令",
    "2. Diagnostic & Error Code Catalog": "2. 诊断与错误码目录",
    "3. Compiler Attributes Reference": "3. 编译器属性参考",
    "4. Architecture Docs & ADRs": "4. 架构设计文档与 ADR",
    "5. Ecosystem Workspaces & Industrial Validation Apps": "5. 生态工作区与工业级验证应用",
    "6. Cross-Compilation Targets (32 Built-In)": "6. 跨平台交叉编译目标（内置 32 目标）",
    "7. Multi-Platform Pre-Releases, Packaging & Org Migration": "7. 多平台预发布包、打包与组织迁移",
    // AI Demo headings
    "Run a Taut-compiled LLM engine directly in your browser": "在浏览器内直接运行由 Taut（饕餮）编译的 LLM 推理引擎",
    "Taut Engine Setup": "Taut 引擎初始化",
    "Local Inference Chat": "本地推理对话",
    "Under the Hood · Compiled Directly by Taut": "底层原理 · 100% 由 Taut 直接编译",
    // taut-lean & 5-Dim Ecosystem Scoreboard headings
    "1. Architecture & TCB": "1. 架构与隔离 TCB",
    "2. 11/11 Strict Parity": "2. 11/11 零公理等价",
    "3. 5-Dim Benchmarks (D-84)": "3. 五维实测基准（D-84）",
    "4. Replay & Certified SMT": "4. 独立内核重放与认证 SMT",
    "5. CLI & Integration": "5. 命令行与集成",
    "1. Zero-Trust-Drift Architecture & Isolated TCB": "1. 零信任漂移架构与隔离 TCB",
    "4. Independent Kernel Replay & Certified SMT-LIB2": "4. 独立内核重放与认证 SMT-LIB2",
    "5. CLI & Taut Toolchain Integration": "5. 命令行与 Taut 工具链集成",
    "Pure-Taut Compilers & Provers vs Industry Baselines": "纯 Taut 编译器与定理证明器 vs 行业基线",
    "Peak RSS Across 11-File Verification Corpus": "11 文件验证语料库峰值常驻内存（RSS）"
  };

  function getStoredLang() {
    try {
      const saved = window.localStorage.getItem("taut_lang");
      if (saved === "zh" || saved === "en") return saved;
    } catch {}
    return "en";
  }

  function applyLang(lang) {
    if (document.documentElement) {
      document.documentElement.lang = lang === "zh" ? "zh-CN" : "en";
    }
    try { window.localStorage.setItem("taut_lang", lang); } catch {}

    // 1. Rich HTML bilingual blocks (`data-zh`)
    document.querySelectorAll("[data-zh]").forEach((el) => {
      if (!el.dataset.enHtml) {
        el.dataset.enHtml = el.innerHTML;
      }
      if (lang === "zh") {
        el.innerHTML = el.dataset.zh;
      } else {
        el.innerHTML = el.dataset.enHtml;
      }
    });

    // 2. Exact-text dictionary for nav, footer, sidebar, and page/section headings across all 9 pages
    document
      .querySelectorAll(".nav-links a, .nav-drawer-list a, .footer-links a, .guide-aside nav a, h1:not([data-zh]), h2:not([data-zh]), h3:not([data-zh])")
      .forEach((el) => {
        if (el.querySelector && el.querySelector("[data-zh], code, span.badge")) {
          return;
        }
        if (!el.dataset.enText) {
          el.dataset.enText = el.textContent.replace(/\s+/g, " ").trim();
        }
        const en = el.dataset.enText;
        if (lang === "zh" && TEXT_ZH[en]) {
          el.textContent = TEXT_ZH[en];
        } else {
          el.textContent = en;
        }
      });

    document.querySelectorAll(".lang-toggle").forEach((btn) => {
      btn.textContent = lang === "zh" ? "EN" : "中文";
      btn.setAttribute("aria-label", lang === "zh" ? "Switch to English" : "切换到中文");
      btn.setAttribute("aria-pressed", String(lang === "zh"));
    });
  }

  function makeToggleBtn() {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "lang-toggle";
    btn.textContent = "中文";
    btn.addEventListener("click", () => {
      const next = ((document.documentElement && document.documentElement.lang) || "").startsWith("zh") ? "en" : "zh";
      applyLang(next);
    });
    return btn;
  }

  if (typeof document.querySelector === "function" && typeof document.createElement === "function") {
    const navList = document.querySelector(".topbar .nav-links");
    if (navList) {
      const li = document.createElement("li");
      li.appendChild(makeToggleBtn());
      navList.appendChild(li);
    }
    const drawerList = document.querySelector(".nav-drawer-list");
    if (drawerList) {
      const li = document.createElement("li");
      li.appendChild(makeToggleBtn());
      drawerList.appendChild(li);
    }
  }

  const initial = getStoredLang();
  if (initial === "zh") {
    applyLang("zh");
  }
})();
