# Manuscript concordance

The source manuscript has 22 numbered theorem-like environments. This is a human mapping of their mathematical content to Lean declarations. The kernel checks the declarations. The mapping from prose to formal statements requires mathematical review.

All Lean names below are relative to `PlanarTiling`. Section numbers in the table refer to the Li–Zhang text. Older module comments and theorem names retain the numbering of *Periods of planar translational tilings*.

| Manuscript | Lean entry or independent check | Scope |
|---|---|---|
| Theorem 1 · sharpness | [`Paper.theorem1` and `theorem1_sum`](../PlanarTiling/Paper.lean) | Unconditional. The proof uses [the 420-rectangle witness](../PlanarTiling/PaperWitness.lean) and excludes every alternative fully periodic tiling of that same region. |
| Theorem 2 · structure | [`Paper.theorem2` and `theorem2_sum`](../PlanarTiling/Paper.lean) | Unconditional. A single new complement supplies both assertions. |
| Lemma 2.1 · two partitions | [`Paper.lemma21`](../PlanarTiling/PaperWitness.lean), [`Table.lemma21`](../PlanarTiling/TableLemma.lean) | Finite triples, unique coverage of every permitted output, exclusion and row-independent first digits. The proof is symbolic. |
| Proposition 3.1 · endpoints | [`CompactMasks.proposition31`](../PlanarTiling/CompactEndpoints.lean) | From actual coverage, full periodicity and any vertical period to the exact equation $Dh=14z$ with $z$ integral. |
| Proposition 3.2 · corners | [`CompactMasks.gap_period`, `no_full`, `proposition32`](../PlanarTiling/CompactNoFull.lean) | The gap argument and 3.1 contradict full periodicity directly. The formal implication in 3.2 follows by contradiction. |
| Corollary 3.3 · no FLC | [`CompactMasks.corollary33`](../PlanarTiling/CompactNoFull.lean) | Every complement of the particular new region lacks finite local complexity. |
| Proposition 4.1 · decomposition | [`Paper.proposition41`](../PlanarTiling/PaperDecomposition.lean) | Derived from a periodic projection and periodization of its layers. The proof removes empty layers and proves disjointness, relative density, FLC and measurable periodic strip targets. |
| Proposition 4.2 · periodic region | [`lemma121_ae`](../PlanarTiling/PeriodicAE.lean) | Includes a positive integer multiple of the prescribed horizontal step and a positive vertical period. |
| Proposition 5.1 · FLC projection | [`proposition104`](../PlanarTiling/ProjectionFLC.lean) | Also provides a period of the projection. |
| Lemma 5.2 and Appendix C · displacements | [`Vague.lemma71_sequence`](../PlanarTiling/VagueDisplacement.lean), [`Sites.lemma71`](../PlanarTiling/Displacement.lean) | Convergence, matching, a clean subsequence and a common displacement line. |
| Corollary 5.3 · attainable differences | [`Sites.finite_lines`](../PlanarTiling/LineTests.lean), [`finite_radial`](../PlanarTiling/Radial.lean), [`finite_split`](../PlanarTiling/SplitDirections.lean) | Finite line cover, radial finiteness and finitely many splitting directions. |
| Lemma 5.4 · local finiteness | [`Project.lemma81_splitting`](../PlanarTiling/VerticalSplitting.lean) | Local finiteness of the projection and of intercomponent differences. |
| Lemma 5.5 · one-sided components | [`Project.lemma82_ae`](../PlanarTiling/MeasurableColumns.lean) | Component dichotomy, common column period, uniform height and a uniform bound. |
| Corollary 5.6 · two components | [`Project.cor83_ae`](../PlanarTiling/MeasurableColumns.lean) | Finite local complexity in the two-component case. |
| Lemma 5.7 · projected periods | [`Project.lemma84_period`](../PlanarTiling/ProjectedSteps.lean) | Rational ratio for a given period with nonzero horizontal component. |
| Lemma 5.8 · difference products | [`Vague.lemma91`](../PlanarTiling/VagueMinimal.lean) | Existence of an annihilator and a product of differences, followed by the minimal-hull dichotomy with a shortest product. |
| Lemma 5.9 · frequencies | [`Frequency.lemma101_measure` and `lemma101_table`](../PlanarTiling/IntegralCosets.lean) | Support grid and a common finite frequency list for the prescribed grid. |
| Lemma 5.10 · coset separation | [`Frequency.lemma102_measure`](../PlanarTiling/IntegralCosets.lean) | Refined step, irrational separation, constant contributions and the nonzero-mean alternative. |
| Lemma 5.11 · support recovery | [`Frequency.lemma103_integral`](../PlanarTiling/MeasureRecovery.lean) | Recovers the original support from the FLC support of a finite difference. |
| Lemma 7.1 · fixed region | [`Paper.lemma71`](../PlanarTiling/GeneralPaper.lean), [`Average.General.fixedRegion`](../PlanarTiling/GeneralFixedRegion.lean) | General a.e. periodic coverage, including multiplicity greater than one. The original allowed sites are retained. |
| Proposition 8.1 · integer model | [`proposition131`](../PlanarTiling/CoordinateForms.lean) | Invertible linear change of coordinates, common finite-index periods and irrational differences of shear rates. |
| Lemma B.1 · separation | [`Paper.separation`](../PlanarTiling/TorsionClasses.lean) | Arbitrary abelian groups, finite support, repeated terms and arbitrary integer weights. To select the class of index $j$, take $c=u_j$. |

## Which region is being checked?

The main entry points use the **new** region. The two names below refer to different subsets of the plane. The shared area does not identify the regions.

| Property | Earlier `starTile` | New `CompactMasks.paperTile` |
|---|---:|---:|
| $k$ | 1,157,625 | 11,025 |
| $N$ | $4k$ | $6k$ |
| $D$ | $2k$ | $2k$ |
| Area | $1/105$ | $1/105$ |
| Divisor of the rescaled vertical period | 6 | 14 |

For the new region, [CompactMasks](../PlanarTiling/CompactMasks.lean) proves both directions of the column enumeration and calculates each residue count. [CompactGeometry](../PlanarTiling/CompactGeometry.lean) treats the offset indexed by the base $b$, the cell congruences and the split at $N$. [CompactRectangles](../PlanarTiling/CompactRectangles.lean) gives 420 nondegenerate rectangles with quadratic vertices. It makes no assertion of minimality.

### The minimum number of commensurability classes

[Paper420](../PlanarTiling/Paper420.lean) specializes the argument in Section 3 to `CompactMasks.paperTile`. The theorem `Paper420.example420` fixes both the region and its explicit tiling set, then quantifies over every countable alternative in the indicator-sum formulation. The theorem `Paper420.many_classes420` gives a lower bound for every finite lattice-coset presentation. Equal rational spans would yield a common full-rank sublattice by [clearing denominators](../PlanarTiling/CommonSublattice.lean). The explicit presentation attains the bound, giving `Paper420.min_classes420`.

### The obstruction for the new region

[CompactWindow](../PlanarTiling/CompactWindow.lean) applies the exact half-open coverage equation to a large period cell. [CompactCounts](../PlanarTiling/CompactCounts.lean) integrates its two directions. [CompactOrbit](../PlanarTiling/CompactOrbit.lean) isolates the irrational cut, joins the two interval portions and samples an integer orbit. Subtracting the counts at heights $t+h$ and $t$ eliminates the lower bound on a positive period. Negation handles negative periods. This proves Proposition 3.1 without needing to construct the manuscript's finite cyclic multiset.

[CompactVertical](../PlanarTiling/CompactVertical.lean) uses the second moment and a test at the bottom face to force a vertical return. The column at index $k$ of type 0 has lower endpoint zero. Every type-1 column starts strictly higher. [CompactLabels](../PlanarTiling/CompactLabels.lean) first isolates the irrational cut, then assigns a second weight to each corner. [CompactExtreme](../PlanarTiling/CompactExtreme.lean) shows that only a single signed pair in the last column survives. Its rescaled displacement is $k+1$ or $-k$. Neither is divisible by 14. The proof of `no_full` thus rules out every candidate with two independent periods, without assuming an initial tiling exists.

### Existence and the finite tables

[`LiftTable.pointwise`](../PlanarTiling/LiftTableCover.lean) turns the table clauses into a unique covering center at **every** point, including boundaries. The input is a predicate on integer representatives with periods $4,11025,11025$. The residue conditions encode two complementary tables. The common first digit is needed in [the choice of row](../PlanarTiling/LiftTableHorizontal.lean).

[TableCells](../PlanarTiling/TableCells.lean) gives explicit encodings and inverse formulas. [TableZero](../PlanarTiling/TableZero.lean) and [TableOne](../PlanarTiling/TableOne.lean) handle the two rows. [TableColumns](../PlanarTiling/TableColumns.lean) accounts for the exceptional move from $2k$ to $6k$. [FiniteRows](../PlanarTiling/FiniteRows.lean) converts the integer conditions into two partitions by a single finite set of triples. [PaperWitness](../PlanarTiling/PaperWitness.lean) supplies the proved input `Table.lemma21` to the tiling construction. [LiftTablePeriods](../PlanarTiling/LiftTablePeriods.lean) proves that the two generating lattices intersect precisely in the vertical integer axis.

The Node.js cross-check uses the same slot formulas as `Table.Cell.slot` by default. With `--alternate` it uses another permissible ordering. In table 0 it projects away the full subgroup fibres of size 15. In table 1 it projects away fibres of size 14. Each translate and each target is constant on those fibres. The program checks multiplicities 0 and 1 on every reduced output and also tracks the first digit across all rows. The Lean proofs do not read the program's output.

### General periodic targets

The statement [`Paper.lemma71`](../PlanarTiling/GeneralPaper.lean) assumes a finite union of integer lattice cosets, binary site values, at least two nonparallel integer steps and vanishing of their difference product on the allowed sites. The target $G$ need only be periodic almost everywhere. Its integer-valued representation records covering multiplicities. The proof uses a rational coordinate projection, resampling that preserves row sums, a compact limit and reduction of the phase degree. [PaperFixedRegion](../PlanarTiling/PaperFixedRegion.lean) also records a separate binary-target specialization.

## Conventions and proof order

- `NullMeasurableSet E volume` expresses measurability for completed Lebesgue measure. `Covers` includes countability. Its equivalence with the indicator sum is [`covers_iff_sum`](../PlanarTiling/Convolution.lean).
- The finite set indexing [`AxisForm`](../PlanarTiling/GroupedCosets.lean) consists of the distinct lattices themselves. Its uniqueness condition includes distinctness of representatives modulo each lattice.
- The shift operator in parts of the library evaluates at $x+u$. In the manuscript the shift evaluates at $x-u$. Reflecting step vectors preserves nonparallelism, lattice membership and minimal length.
- Point measures in the frequency lemmas use a positive variation measure and a unit complex phase. The support and boundedness assumptions are explicit in the theorem types.
- Sections 4–7 use an alternative dependency order. The existing structural proof [`theoremA`](../PlanarTiling/MainTheorems.lean) supplies a periodic projection used to derive 4.1. The Lean proof of `theoremA` does not invoke that derived proposition. No result from the paper is added as an axiom.
