# Contributing to GameTheoryLib

## Your first contribution

Start with one change that a reviewer can understand in a sitting. Check the
[issues](https://github.com/GameTheoryLib/GameTheoryLib/issues) and
[open PRs](https://github.com/GameTheoryLib/GameTheoryLib/pulls) for overlap.

| What you want to do | Where to start |
|---|---|
| Fix a bug, improve a proof or documentation, add a test, or use existing definitions for a lemma, corollary or worked example | [Start a branch](#start-a-branch) and open a PR directly. No issue needed. |
| Claim a [roadmap item](ROADMAP.md), formalize a substantial theorem, or introduce a new model, foundational definition or research direction | [Propose the work](https://github.com/GameTheoryLib/GameTheoryLib/issues/new?template=propose-theorem.yml) or comment on the existing issue. |
| Change an existing public statement, reorganize the library, or change dependencies or the toolchain | [Discuss the change in an issue](https://github.com/GameTheoryLib/GameTheoryLib/issues/new/choose) and identify affected users. |
| Formalize a whole paper | [Start a downstream project](#contribute-results-from-a-paper). |

For work that needs discussion, wait for **one maintainer** to agree on scope
and placement before investing in the implementation. A short issue comment
is enough. An informal statement with the assumptions and a useful example
is a good starting point. If you're unsure, ask in an issue.

For example, a corollary comparing two ways to encode a controller's signal
can go straight to a PR. Even a one-line change to the shared definition of
[an observation](GameTheoryLib/Dynamic/Observation.lean) needs discussion first.

### AI assistance

We welcome AI-assisted and AI-generated contributions, including proofs,
examples, documentation and PR descriptions. Please mention substantial
assistance in a sentence describing what the tool did. As the contributor,
review the result, check the references, and be ready to explain your choices
and respond to feedback. The same review standards apply to everyone.
See [AGENTS.md](AGENTS.md) for instructions for coding agents.

## Start a branch

You'll need Git, [Lean via elan](https://lean-lang.org/install/) and Node.js
20 or newer. [Fork GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib/fork)
and replace `YOUR-USERNAME` below with your GitHub username.

```sh
git clone https://github.com/YOUR-USERNAME/GameTheoryLib.git
cd GameTheoryLib
git remote add upstream https://github.com/GameTheoryLib/GameTheoryLib.git
git fetch upstream
git switch --no-track -c feat/my-theorem upstream/main
```

On a fresh checkout, run `node check.mjs --cache`. It downloads the Mathlib
cache for the modules we import and runs the full verification suite.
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
- Maintainers coordinate phase numbering, roadmap and architecture updates,
  README summaries and blueprint coverage. For a routine lemma you can leave
  those files alone. For a [full subphase](PHASES.md#working-one-subphase-at-a-time),
  agree in the issue who will handle the plan, example and
  [completion checks](PHASES.md#completion-checks).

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
- **Axiom auditing:** [Audit.lean](Audit.lean) automatically verifies **every**
  declaration across all `GameTheoryLib/**/*.lean` files against
  `{propext, Classical.choice, Quot.sound}`. Add a `#print axioms` line in
  `Audit.lean` only for **headline / landmark theorems**, under the matching
  phase or worked-example pillar subsection.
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
once the local catalog is current.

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

We aim to reply within a week. A full review can take longer. If we decline a
proposal or PR, we'll explain why. For a first contribution, getting feedback
on one PR before starting related work can save you time.

Before merging, maintainers check that **Lean and website** passes and
review comments are resolved. An external PR needs one maintainer's approval.
For mathematical results, reviewers compare the Lean statement and assumptions
with the cited material and check the example or consumer test.
The [Check workflow](.github/workflows/check.yml) runs `node check.mjs --cache`
and verifies that tracked files stay clean. Merging to `main` automatically
deploys the verified site via [pages.yml](.github/workflows/pages.yml).
