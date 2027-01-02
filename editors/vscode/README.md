# Taut VS Code Extension

First-class IDE support for [Taut](../../README.md) powered by the built-in `taut lsp` language server:

- **Syntax Highlighting** (`syntaxes/taut.tmLanguage.json`): keywords, `comptime`, `macro`, `unsafe`, `defer`, `where`/`requires`/`ensures`, `@ffi.repr(C)`/`@ffi.packed`/`@web.get`/`@web.post`/`@gpu.kernel`/`@verify.model_check`, SIMD vector types, triple-quoted strings.
- **Real-Time Diagnostics**: syntax errors + L0/L1 formal verification diagnostics with Z3 counterexamples as you type (unsaved buffers supported via package overlays).
- **Rich Hover**: function signatures, `requires`/`ensures` contracts, refinement predicates, `@ffi.repr(C)`/`@ffi.packed`/`union`/`@ffi.repr(UIntN)` bitfield exact byte/bit layout tables, and L0/L1 proof summaries.
- **Go to Definition**: jump to declarations within the current file or imported packages.
- **Completion**: keywords, primitive & SIMD types, in-scope items, `@attribute` completion, and `.` member / package completion.
- **Document Symbols & Canonical Formatting**: outline view + `taut fmt`.
- **3-Mode Proof Display (`taut.proofDisplay.style`)**: non-destructive live switcher between **Default** (raw source), **Math (`∀ ⊢ ⇒`)** (`requires` → `⊩`, `ensures` → `⊢`, `invariant` → `□`, `decreases` → `↓`, `proof fn` → `Theorem`, `forall` → `∀`, `exists` → `∃`, `==>`/`=>` → `⇒`, `&&` → `∧`, `||` → `∨`, `!=` → `≠`, `<=` → `≤`, `>=` → `≥`, `!` → `¬`, `==` → `=`), and **Programming (`forall / =>`)** (converts math symbols back to canonical ASCII Taut syntax). Switch with `Cmd+Alt+M` / `Ctrl+Alt+M`, the status bar item, or the Live Proof Goals panel toolbar — the active cursor line always reveals raw source for effortless editing.
- **Live Proof Goals Infoview (`Cmd+Alt+G` / `Ctrl+Alt+G`)**: real-time hypotheses, branch assumptions, open goals, D-85 tactic suggestions, step history, `calc` chain edges, and kernel verification badges.

## Packaging & Installation

```bash
cd editors/vscode
npm install --omit=dev
npm run package -- --out /tmp/taut-language-enhanced.vsix
code --install-extension /tmp/taut-language-enhanced.vsix
```

## Development & Verification

```bash
cd editors/vscode
npm test
```

Configure `taut.executable` in VS Code settings if `taut` is not on your `PATH` (by default it auto-detects `target/release/taut` or `target/debug/taut` inside the workspace).
