# The periodic tiling conjecture in ℝ²

Lean 4 formalization of the main results of *The periodic tiling conjecture in ℝ²* by Heng Li and Zhiwei Zhang.

**How much periodicity can a planar translational tile guarantee?** Every bounded measurable tile of positive area admits a tiling with a nonzero period. Two independent periods cannot always be guaranteed. The paper gives a union of 420 rectangles for which *every* tiling set fails to be fully periodic.

[Main theorems](PlanarTiling/Paper.lean) · [420-rectangle example](PlanarTiling/PaperWitness.lean) · [All 22 numbered results](docs/RESULTS.md) · [Verification record](docs/VERIFICATION.md) · [中文说明](docs/README.zh-CN.md)

## Authors’ statement on AI use and verification

We used GPT-6.3 Astra to generate and check the proofs and to write the manuscript. We have personally checked and understood some of the arguments. Both main theorems have been formalized and verified in Lean 4 (see [the Lean project](https://github.com/zhiwei-sdu/lean/tree/main/The%20periodic%20tiling%20conjecture%20in%20%E2%84%9D%C2%B2)). Once we have completed our review of the proofs, we plan to submit a revised version of the manuscript to arXiv. We take responsibility for this submission.

## What Lean checks

The two main theorems are proved in Lean 4. The [statement guide](docs/RESULTS.md) maps all 22 numbered results to formal declarations. Some formal arguments follow a different proof from the manuscript. The odd-multiplier extension in Appendix A lies outside the formalization.

Start in [Paper.lean](PlanarTiling/Paper.lean). All names below have prefix `PlanarTiling.`.

| Name | Quantifiers and conclusion |
|---|---|
| `Paper.theorem1` | Some finite union of rectangles tiles the plane. Every tiling set of that region lacks two independent periods. |
| [`Paper.witness420`](PlanarTiling/PaperWitness.lean) | The particular region has a 420-rectangle presentation, area $1/105$, and an explicit two-lattice tiling. No complement has finite local complexity. |
| [`Paper420.min_classes420`](PlanarTiling/Paper420.lean) | Among all tilings of this example represented by finite unions of lattice cosets, the least possible number of commensurability classes is two. |
| `Paper.theorem2` | Every bounded, Lebesgue-measurable, positive-area tile has a tiling set with a nonzero period and the stated disjoint coset decomposition in orthonormal coordinates. |
| `Paper.theorem1_sum`, `Paper.theorem2_sum` | The same results expressed using almost-everywhere sums of indicators. |

The new tiling set in Theorem 2 may be different from the one in the hypothesis. [AxisForm](PlanarTiling/GroupedCosets.lean) requires a common positive vertical period and a common positive horizontal step. Its uniqueness clause distinguishes the lattice, the coset representative, and the lattice point. [Plane.lean](PlanarTiling/Plane.lean) defines the region, coverage and period predicates.

## Reproduce the checks

Use [elan](https://github.com/leanprover/elan) and Git. Clone this repository and run the following commands.

```sh
git clone https://github.com/zhiwei-sdu/lean.git
cd "lean/The periodic tiling conjecture in ℝ²"
lake exe cache get
lake build
lake env lean -DwarningAsError=true MainAudit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

The project pins Lean 4.24.0, Mathlib [f897ebcf](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7), and the transitive dependencies in [lake-manifest.json](lake-manifest.json). The first build needs access to the dependencies and their caches. The source archive excludes precompiled proofs.

- [MainAudit.lean](MainAudit.lean) prints the principal types, definitions and dependencies.
- [Replay.lean](Replay.lean) imports only external dependencies into its base environment, replays the safe project declarations in Lean's kernel and checks transitive axiom dependencies across all theorem declarations. It rejects project postulates, proof placeholders and unexpected axioms.
- [Audit.lean](Audit.lean) requests an individual axiom report for each listed theorem. To run the full check separately, use `lake env lean -DwarningAsError=true Audit.lean`. PowerShell 7 users can run `./verify.ps1` to build, validate the full report and run replay.
- [GitHub Actions](../.github/workflows/lean.yml) runs the checks on pushes and pull requests. The workflow can also be started manually.

The only accepted logical dependencies in the axiom checks are `propext`, `Classical.choice` and `Quot.sound`. The scripts and workflow are inspection tools. The proof terms are in [PlanarTiling/](PlanarTiling/). The [local kernel replay](docs/VERIFICATION.md#final-kernel-replay) covered 545 modules and 4,692 theorem declarations, including generated lemmas.

## Independent finite check

With Node.js installed, the following two commands need no third-party packages.

```sh
node scripts/check-project.cjs
node scripts/check-partitions.cjs
```

The second command uses the slot assignment from the Lean proof. It enumerates 2,293,200 triples and checks both tables on all 11,025 rows, including excluded outputs and row independence of the first digit. Pass `--alternate` to check a second numbering allowed by Appendix A. See [the scope guide](docs/RESULTS.md) for how this finite computation relates to the proof.

## Provenance

The underlying library began as a formalization of *Periods of planar translational tilings*. Some file comments use the earlier section numbering. The Lean development was produced with AI assistance. The [verification record](docs/VERIFICATION.md) identifies the manuscript version by its SHA-256 digest.
