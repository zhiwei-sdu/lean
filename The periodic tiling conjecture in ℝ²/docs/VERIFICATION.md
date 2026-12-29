# Verification record

The reference manuscript is *The periodic tiling conjecture in ℝ²* by Heng Li and Zhiwei Zhang. Its SHA-256 digest is `C4B1BDFE98024969CAA8DEDFC5D958D61FB9D2B4A5B7805B32DDE92D6FDB0A77`. This digest identifies the source before any later edits to the disclosure statement. The manuscript itself is not redistributed here.

## Scope

The [concordance](RESULTS.md) covers the 22 numbered mathematical statements and the specified 420-rectangle construction. Mathematical correspondence with the prose is a review judgment. The Lean kernel checks the formal types and proof terms. Different proofs are used in several places, notably the corner obstruction, the order of the structural reductions, and the general fixed-region lemma.

The optional *Larger examples* discussion in Appendix A for arbitrary odd multipliers $s$ is outside this formalization. The region in [PaperWitness.lean](../PlanarTiling/PaperWitness.lean) is the main example $s=1$. This record makes no claim of a line-by-line check of historical remarks, citations or unnumbered variants.

## Environment and method

- Lean 4.24.0 on Windows x86-64, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
- Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. All nine package revisions in the lockfile were matched against the local Git checkouts. Lake loaded the manifest in an offline scratch directory.
- Local verification used compiled dependencies. The 505 unchanged library sources were compared by SHA-256 with the prior successful build. The 39 additional library modules and the updated root were compiled with warnings treated as errors across successive local builds. For this release, we added three theorems in [Paper420.lean](../PlanarTiling/Paper420.lean), recompiled the root, reran MainAudit and replayed the library. The final library was replayed from an external base environment. A clean network download and a hosted GitHub Actions run were not part of this local check.
- Axiom reports were computed in batches. The individual reports include the three new declarations printed in the latest MainAudit run. The reports were matched by declaration name against the complete [Audit.lean](../Audit.lean) list. The transitive check in [Replay.lean](../Replay.lean) was also run on the final assembled environment.
- Node.js 24.22.3 was used for the two optional enumerations. Both the default slot assignment and the alternative numbering checked 2,293,200 triples and 11,025 rows per table. The enumeration is independent of the kernel proof.

## Reading the reports

[Principal statements](MAIN-AUDIT.md) reproduces the output of [MainAudit.lean](../MainAudit.lean). The [per-theorem report](AXIOMS.md) is the UTF-8 audit output, sorted by declaration name. [SHA256SUMS](SHA256SUMS) lists files relative to the paper directory containing `lakefile.toml`. From that directory, run `sha256sum -c docs/SHA256SUMS` to check them.

Replay starts with no project modules in its base environment. The eight excluded declarations are compiler-generated runtime helpers ending in `_unsafe_rec`. None is a theorem. The count of all theorem declarations includes generated lemmas and differs from the number of named audit entries and from the number of statements in the paper.

## Final kernel replay

```text
Outside the safe kernel fragment = PlanarTiling.Masks.blocks._unsafe_rec
Outside the safe kernel fragment = PlanarTiling.IntegerLevel.window._unsafe_rec
Outside the safe kernel fragment = PlanarTiling.IntegerLevel.rounds._unsafe_rec
Outside the safe kernel fragment = PlanarTiling.IntegerLevel.maskAt._unsafe_rec
Outside the safe kernel fragment = PlanarTiling.Frequency.signedDiff._unsafe_rec
Outside the safe kernel fragment = PlanarTiling.Distribution.productD._unsafe_rec
Outside the safe kernel fragment = PlanarTiling.Distribution.Jet._unsafe_rec
Outside the safe kernel fragment = PlanarTiling.Distribution.symbols._unsafe_rec
Project modules reachable from PlanarTiling = 545
Distinct project constants = 6126
Theorem declarations including generated lemmas = 4692
Runtime helpers excluded by replay = 8
Project postulates and proof placeholders = 0
Base environment contains no PlanarTiling imports.
Repeated copies of theorem statements = 10
Statements also present in the base environment = 0
Replaying 6118 declarations.
Public theorems found after kernel replay = 2836
Transitive axiom dependencies for 4692 theorems = #[propext, Quot.sound, Classical.choice]
Kernel replay passed.
```
