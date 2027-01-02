# Contributing to GameTheoryLib

## Your first contribution

Check the [issues](https://github.com/GameTheoryLib/GameTheoryLib/issues) and
[open PRs](https://github.com/GameTheoryLib/GameTheoryLib/pulls) for overlap.

- **[Open a PR directly](#start-a-branch)** for a focused fix, test or
  documentation improvement. You can also submit a small lemma, corollary
  or worked example using existing definitions, even in a new file.
- **Start with an issue** for a [roadmap item](ROADMAP.md), major theorem,
  new model or shared definition, or changes to existing public statements,
  library structure, dependencies or the toolchain. If a change is too large
  to review in one sitting, discuss how to split it first, even within
  existing theory.
- **Formalizing a paper?** [Start a downstream project](#contribute-results-from-a-paper).

When discussion is needed, join an existing issue or
[open one](https://github.com/GameTheoryLib/GameTheoryLib/issues/new).
For a new
[mathematical proposal](https://github.com/GameTheoryLib/GameTheoryLib/issues/new?template=propose-theorem.yml),
an informal statement and its assumptions are enough. Before coding,
agree on scope with a maintainer, including module placement
and phase numbering where relevant. If you already opened a PR, we can settle
scope in that thread before detailed review.

AI-assisted and AI-generated contributions are welcome. Disclosure is optional.
You're responsible for the accuracy and maintainability of your work and for
checking its references.

## Start a branch

For a typo or minor wording fix, you can edit directly on GitHub and let CI
run the checks. No local setup is needed.

To work locally, you'll need Git, [Lean via elan](https://lean-lang.org/install/)
and Node.js 20 or newer. [Fork GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib/fork)
and replace `YOUR-USERNAME` below with your GitHub username.

```sh
git clone https://github.com/YOUR-USERNAME/GameTheoryLib.git
cd GameTheoryLib
git remote add upstream https://github.com/GameTheoryLib/GameTheoryLib.git
git fetch upstream
git switch --no-track -c feat/my-theorem upstream/main
```

On a fresh checkout, run `node check.mjs --cache`. It downloads the Mathlib
cache for the modules we import, runs the full checks and generates
`website/catalog.json` for subsequent `--site` checks.
No `npm install` is needed. Keep `lean-toolchain` and
`lake-manifest.json` unchanged unless making an intentional dependency update.

## Develop

| While working on | Quick feedback from the repository root |
|---|---|
| One Lean module + pillar tests | `lake build --wfail GameTheoryLib.NormalForm.TwoPlayer tests.NormalFormConsumer` (substitute your module/suite) |
| Cached consumer test suite | `lake test --wfail` |
| Full Lean + tests + audit | `lake build --wfail GameTheoryLib tests` then `lake env lean -EhasSorry Audit.lean` |
| Website / blueprint / docs only | `node check.mjs --site` or `node website/build.mjs --serve` |

### What belongs in the PR

- Search Mathlib and GameTheoryLib for existing results. Include the proof,
  docstrings, any necessary imports and a test using the public API. For
  theory, use `tests/<Pillar>Consumer.lean` like the
  [Dynamic suite](tests/DynamicConsumer.lean).
- For each main result, [explain the sources and any differences](REFERENCES.md#citing-a-result).
  For a library corollary, naming the declarations it follows from is enough.
  Update the reference register and bibliography when introducing a source.
- For a [full subphase](PHASES.md#working-one-subphase-at-a-time), follow the
  [completion checks](PHASES.md#completion-checks) for the example, blueprint
  and project documentation.

### Library conventions

- **Pillar layout:** Place modules in the matching active pillar under
  `GameTheoryLib/` (inspect existing directories first). Create new pillar
  directories only when adding actual proofs.
- **Root, umbrellas, and examples:** Every subdirectory `D/` under
  `GameTheoryLib/` has an import-only sibling umbrella `D.lean` (with a
  `# Title` + summary docstring and zero declarations). Re-export active theory
  pillar umbrellas in [GameTheoryLib.lean](GameTheoryLib.lean). Keep worked
  games and counterexamples under `GameTheoryLib/Examples/` and re-export them
  in [GameTheoryLib/Examples.lean](GameTheoryLib/Examples.lean). Leaf modules
  must import specific leaf modules rather than umbrella barrels.
- **Papers.** Start each new formalization in a downstream Lean project.
  Follow the [paper contribution workflow](#contribute-results-from-a-paper)
  to propose reusable pieces separately.
- **Lean 4 modules, linters & minimal assumptions:** Use Lean 4's `module` header
  (`module`, `public import`, `@[expose] public section`), keep declarations in
  the `GameTheoryLib` namespace, reuse Mathlib first, and prefer `Finite` over
  `Fintype` or `Preorder` over `LinearOrder` whenever the proof allows it.
  [lakefile.toml](lakefile.toml) sets `autoImplicit = false` and
  `weak.linter.mathlibStandardSet = true` for the library. Declare named
  universes with `universe` and bind variables with `variable` or in the
  declaration itself. Avoid explicit `@`-plumbing in public signatures.
  `node check.mjs` builds with `--wfail`.
- **Docstrings and citations.** Write a clear module header (`/-! # Title ... -/`)
  and declaration docstrings (`/-- ... -/`). Follow the
  [citation format](REFERENCES.md#citing-a-result) for textbook or paper results.
  `doc-gen4` (under `docbuild/`) generates the full `/docs/` API reference and
  [website/Inspect.lean](website/Inspect.lean) extracts summaries and proof
  dependencies — you do **not** need to edit `website/lib/notes.mjs` for new
  declarations or modules.
- **Axiom auditing.** [Audit.lean](Audit.lean) automatically checks every
  library declaration against `{propext, Classical.choice, Quot.sound}`.
  Add `#print axioms` only for landmark theorems. Routine lemmas and
  corollaries need no edits to `Audit.lean`.
- **Consumer tests & merge-friendly organization:** Add worked-example checks
  to the matching per-pillar suite under `tests/Examples/<Pillar>Consumer.lean`
  (keeping [tests/ExamplesConsumer.lean](tests/ExamplesConsumer.lean) as a small
  umbrella smoke test). Keep sections in `tests/Examples/<Pillar>Consumer.lean`
  and [tests/MathlibExtrasConsumer.lean](tests/MathlibExtrasConsumer.lean),
  tables in [REFERENCES.md](REFERENCES.md), and entries in
  [blueprint/src/references.bib](blueprint/src/references.bib) sorted
  alphabetically. Keep umbrella docstrings concise at the topic level.
- **Catalog generation & verification:** `website/catalog.json` is generated
  locally (and gitignored) whenever you run `node check.mjs` or
  `node website/build.mjs --refresh`. Keep both `website/catalog.json` and
  `website/dist/` out of Git.

### Contribute results from a paper

Use your own repository or a project in the community archive
[GameTheoryLib/papers](https://github.com/GameTheoryLib/papers) for every new
paper, including classics. Pin GameTheoryLib to a commit and build the paper
against its public API. The [formalization guide](https://gametheorylib.org/formalize.html)
includes a sample Lake configuration.

1. **Keep the paper downstream.** Record the edition and result numbers.
   Keep the paper's notation, specialized models, local lemmas, numbered
   theorems, tables and errata with its proofs. Reuse existing structures
   and prove how the paper's conventions translate to them.
2. **Propose reusable pieces separately.** Search Mathlib and GameTheoryLib
   first. Use `MathlibExtras/` for general mathematics that imports no game
   modules, the owning pillar for reusable game theory, and `Examples/` for
   independently useful games or counterexamples. Cite the source, choose
   a descriptive name and include a consumer test. Once the PR merges,
   update the paper's pin and rebuild against the public API.
3. **Account for missing material.** If the proof needs a result you have
   not proved, make it an explicit Lean hypothesis and mark the conclusion
   conditional in the paper notes and report. Never fill a gap with an axiom,
   `sorry` or `admit`. List independent exclusions such as unused numerical
   experiments and explain why they are outside scope.
4. **Submit or list the paper.** Check the downstream build and axioms in
   its own project. Submit a pinned folder by PR to the archive or use its
   [submission form](https://github.com/GameTheoryLib/papers/issues/new?template=submit-paper.yml)
   to request a listing. Maintainers follow the
   [website checklist](website/README.md#adding-a-formalized-paper).

The [in-tree paper maps](GameTheoryLib/Papers.lean) are frozen to
`Candogan2011` and `MondererShapley1996b`. Keep existing imports working.
New maps and additional numbered claims belong downstream. See the
[placement rules](ARCHITECTURE.md#paper-formalizations).

## Verify and submit

Run `node check.mjs` for changes to Lean (including `website/Inspect.lean`),
tests or build configuration. This checks conventions, builds the library
and consumer tests with `--wfail` and `-EhasSorry`, runs [Audit.lean](Audit.lean),
refreshes the catalog when needed and runs the website tests.
For docs, blueprint or website-only changes, use `node check.mjs --site`
once the local catalog is current. For minor wording fixes, CI alone is fine.

Stage your changes and check the diff.

```sh
git status --short
git diff --cached --check
```

Commit your changes and push your branch with `git push -u origin HEAD`.
Open a PR against `main` in `GameTheoryLib/GameTheoryLib`. Link any proposal,
explain what changed and why, and report the checks you ran. Call out changes
to existing public statements and update their callers.

## Review

If you plan several related PRs, consider getting feedback on the first one
before starting the rest.

Reviewers compare mathematical statements and assumptions with the cited
material and check the example or consumer test. If we decline a proposal or
PR, we'll explain why.

Before merging, maintainers check that **Lean and website** passes and review
comments are resolved. An external PR needs one maintainer's approval.
The [Check workflow](.github/workflows/check.yml) runs `node check.mjs --cache`
and verifies that tracked files stay clean. Merging to `main` automatically
deploys the verified site via [pages.yml](.github/workflows/pages.yml).
