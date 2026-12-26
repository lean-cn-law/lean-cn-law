# Experimental Lean term preview

This is an opt-in, read-only editor preview for indexed `use_term` references.
It runs the actual Lean language server on the editor buffer with the necessary
imports inserted in memory. It never edits either the saved file or the editor
buffer. It is not yet a replacement for the repository's normal build or CI.

To try it in an isolated VS Code workspace on macOS or Linux:

1. Use the complete indexed `terminology-catalogue.sqlite` at the exact commit with provider modules already built. Start a separate VS Code instance with
   `CNLAW_TERM_PREVIEW_INDEX` set to the absolute path of that index and
   `CNLAW_TERM_PREVIEW_REVISION` set to its expected 40-character revision.
   A separate user-data directory gives the new process that environment.
2. In that workspace only, add `"lean4.envPathExtensions": ["tools/lean-preview"]`
   and reload the window. The launcher intercepts only `lake serve`, and only
   when both variables are set. Everything else still runs the real Lake.
3. Remove that workspace setting and reload to revert. No global settings
   or Lean extension files are changed.

Diagnostics, hover, definition locations, and InfoView's built-in goals,
error details, go-to requests, and semantic highlighting are mapped to source coordinates. The same
preview applies to `use_term` inside `formalized_article`; it does not change the
article's syntax, interpretation or exported model.
When an index is stale, ambiguous or cyclic, imports are not injected; Lean
checks the original text and the cause is logged in the Lean output. Quick fixes with immediate edits to the same document are mapped back to the authored buffer. Lazy actions, commands, cross-file edits, unsupported widget RPCs remain disabled on buffers with generated imports rather than using wrong coordinates.
It is not enabled by the repository.

### Large catalogues

The live server reads `terminology-catalogue.sqlite`, the full catalogue
with indexed lookup tables. Interpretation models, citations, histories, and
other sections are kept in that same database. The editor reads only the
binding rows needed by its current references. The richer author lookup uses
the same database, for example
`python3 scripts/query_terminology.py --index terminology-catalogue.sqlite --require-full-at SHA 术语`.

A verified CI job publishes the SQLite catalogue. Convert an existing verified
JSON exchange file with `python3 scripts/term_binding_index.py --index INDEX.json --output terminology-catalogue.sqlite --commit SHA`.
Lean hands off one JSON record at a time and the database importer streams
them rather than decoding a full catalogue at once. Explanation records are
compressed separately from lookup rows. Ordinary source-occurrence pagination
reads only the requested records, even for a widely reused term. Scope-filtered
comparisons retain their existing semantics and can still examine all matching
occurrences. Bulk comparisons still accept JSON for compatibility. Ambiguous
or stale references fail; the catalogue does not choose among legal readings.

A repeatable synthetic scale probe is
`python3 tools/lean-preview/benchmark_catalogue.py --records 250000`. It
measures catalogue import, memory, and indexed queries separately from Lean
startup or recompilation.

### Real-article regression

With the project built and the same pinned index, set
`CNLAW_REAL_PREVIEW_INDEX` and `CNLAW_REAL_PREVIEW_REVISION`, then run
`lake env python3 -m unittest discover -s scripts/tests/editor -p test_lean_term_preview_real_article.py`.
This verifies that declarations inside the real Article 2 macro jump to the
numbered Article 1 source without changing either file. Run through Lake:
compiled objects alone are not enough for Lean's go-to-definition; the language
server also needs the package source search path.

### Command-line check

Run `python3 scripts/check_term_preview_build.py --index INDEX --revision SHA FILE.lean`
from the checkout root. For dependencies also being checked, list those files
too; they are compiled first into a temporary object directory. Unlisted
dependencies are taken from the existing Lake build. Like the editor, this
check refuses unresolved references and import cycles without changing the
source or the checkout's Lake objects.

CI has a separate regression step for the preview and staged compiler. The
optional “Verify a full Lean term-import snapshot” workflow fetches the full
catalogue from the exact successful main build given as input, then runs the
isolated complete build. The ordinary release build still uses its existing explicit imports; the preview
step does not replace any release or semantic conformance checks.

For a full standard Lake build in isolation, run
`python3 scripts/build_term_import_snapshot.py --index INDEX --index-commit BASE_SHA --source-commit SOURCE_SHA CnLaw`.
Both SHAs must be explicit, and the index commit must be an ancestor of the
source. The fresh checkout builds the usual Lake target (including downstream
imports). It refuses an indexed provider that changed since the base. It does
not consume uncommitted source edits, publish its artifacts, or alter the
original checkout or its Lake cache. A fresh checkout may fetch pinned Lake
dependencies; it does not run `lake update`.

This is a rollout path, not the default release job: a release job must supply
a previously verified index before compilation, then export and check its own
new index after compilation. Starting with a catalogue exported only after
the same source has built would create a bootstrap dependency.
