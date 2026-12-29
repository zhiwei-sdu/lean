# Statements and axiom dependencies

Local Lean output for [MainAudit.lean](../MainAudit.lean).

```text
def PlanarTiling.Admissible : Region → Prop :=
fun Ω => Bornology.IsBounded Ω ∧ MeasureTheory.NullMeasurableSet Ω MeasureTheory.volume ∧ 0 < MeasureTheory.volume Ω
def PlanarTiling.Covers : Region → Region → Prop :=
fun Ω Λ => Set.Countable Λ ∧ ∀ᵐ (x : Plane), ∃! a, a ∈ Λ ∧ x - a ∈ Ω
def PlanarTiling.multiplicity : Region → Region → Plane → ENNReal :=
fun Ω Λ x => ∑' (a : ↑Λ), Set.indicator Ω (fun x => 1) (x - ↑a)
def PlanarTiling.Tile : Region → Prop :=
fun Ω => Admissible Ω ∧ ∃ Λ, Covers Ω Λ
def PlanarTiling.Full : Region → Prop :=
fun Λ => ∃ u v, det u v ≠ 0 ∧ Period Λ u ∧ Period Λ v
def PlanarTiling.Period : Region → Plane → Prop :=
fun Λ v => ∀ (x : Plane), x ∈ Λ ↔ x + v ∈ Λ
structure PlanarTiling.AxisForm (B : Region) (t N : ℝ) (S : Set Region) (D : Region → Region) : Prop
number of parameters: 5
fields:
  PlanarTiling.AxisForm.vertical : 0 < t
  PlanarTiling.AxisForm.horizontal : 0 < N
  PlanarTiling.AxisForm.finite : S.Finite
  PlanarTiling.AxisForm.nonempty : S.Nonempty
  PlanarTiling.AxisForm.shape : ∀ L ∈ S, ∃ s, L = lattice (0, t) (N, s)
  PlanarTiling.AxisForm.letters : ∀ L ∈ S, Set.Finite (D L) ∧ Set.Nonempty (D L)
  PlanarTiling.AxisForm.sets : B = ⋃ L ∈ S, D L + L
  PlanarTiling.AxisForm.unique : ∀ L ∈ S,
      ∀ K ∈ S, ∀ a ∈ D L, ∀ b ∈ D K, ∀ p ∈ L, ∀ q ∈ K, a + p = b + q → L = K ∧ a = b ∧ p = q
  PlanarTiling.AxisForm.period : Period B (0, t)
constructor:
  PlanarTiling.AxisForm.mk {B : Region} {t N : ℝ} {S : Set Region} {D : Region → Region} (vertical : 0 < t)
    (horizontal : 0 < N) (finite : S.Finite) (nonempty : S.Nonempty) (shape : ∀ L ∈ S, ∃ s, L = lattice (0, t) (N, s))
    (letters : ∀ L ∈ S, Set.Finite (D L) ∧ Set.Nonempty (D L)) (sets : B = ⋃ L ∈ S, D L + L)
    (unique : ∀ L ∈ S, ∀ K ∈ S, ∀ a ∈ D L, ∀ b ∈ D K, ∀ p ∈ L, ∀ q ∈ K, a + p = b + q → L = K ∧ a = b ∧ p = q)
    (period : Period B (0, t)) : AxisForm B t N S D
def PlanarTiling.RectangleUnion : Region → Prop :=
fun Ω =>
  ∃ n a b c d,
    (∀ (i : Fin n), a i < b i ∧ c i < d i ∧ Quadratic (a i) ∧ Quadratic (b i) ∧ Quadratic (c i) ∧ Quadratic (d i)) ∧
      Ω = ⋃ i, Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i)
structure PlanarTiling.Table.FiniteModel.Partitions (D : Finset Table.FiniteModel.Triple) : Prop
number of parameters: 1
fields:
  PlanarTiling.Table.FiniteModel.Partitions.outside : ∀ (t : Bool) (r : Table.FiniteModel.J)
      (z : Table.FiniteModel.Point), ¬Table.Allowed t ↑↑z.2 → ∃! p, Table.FiniteModel.represents D t r z p
  PlanarTiling.Table.FiniteModel.Partitions.excluded : ∀ (t : Bool) (r : Table.FiniteModel.J)
      (z : Table.FiniteModel.Point) (p : Table.FiniteModel.Point × Table.FiniteModel.Triple),
      Table.FiniteModel.represents D t r z p → ¬Table.Allowed t ↑↑z.2
  PlanarTiling.Table.FiniteModel.Partitions.common_digit : ∀ (t : Bool) (r s : Table.FiniteModel.J)
      (z : Table.FiniteModel.Point) (p q : Table.FiniteModel.Point × Table.FiniteModel.Triple),
      Table.FiniteModel.represents D t r z p → Table.FiniteModel.represents D t s z q → p.1.1 = q.1.1
constructor:
  PlanarTiling.Table.FiniteModel.Partitions.mk {D : Finset Table.FiniteModel.Triple}
    (outside :
      ∀ (t : Bool) (r : Table.FiniteModel.J) (z : Table.FiniteModel.Point),
        ¬Table.Allowed t ↑↑z.2 → ∃! p, Table.FiniteModel.represents D t r z p)
    (excluded :
      ∀ (t : Bool) (r : Table.FiniteModel.J) (z : Table.FiniteModel.Point)
        (p : Table.FiniteModel.Point × Table.FiniteModel.Triple),
        Table.FiniteModel.represents D t r z p → ¬Table.Allowed t ↑↑z.2)
    (common_digit :
      ∀ (t : Bool) (r s : Table.FiniteModel.J) (z : Table.FiniteModel.Point)
        (p q : Table.FiniteModel.Point × Table.FiniteModel.Triple),
        Table.FiniteModel.represents D t r z p → Table.FiniteModel.represents D t s z q → p.1.1 = q.1.1) :
    Table.FiniteModel.Partitions D
def PlanarTiling.CompactMasks.IrrationalVertical : Prop :=
∀ (A : Region), Covers CompactMasks.paperTile A → Full A → ∃ h, (∀ (q : ℚ), h ≠ ↑q) ∧ Period A (0, h)
def PlanarTiling.SharpExample : Region → Prop :=
fun Ω =>
  Admissible Ω ∧
    RectangleUnion Ω ∧
      MeasureTheory.volume Ω = 1 / 105 ∧
        (∃ Λ, Covers Ω Λ ∧ ∃ P, P.Realizes Λ ∧ P.Two) ∧ ∀ (Λ : Region), Covers Ω Λ → ¬Full Λ
def PlanarTiling.Shift.FullIn : AddSubgroup Plane → Shift.Config → Prop :=
fun L f => ∃ u ∈ L, ∃ d ∈ L, det u d ≠ 0 ∧ Shift.Invariant f u ∧ Shift.Invariant f d
PlanarTiling.Paper.theorem1 : ∃ E, RectangleUnion E ∧ Tile E ∧ ∀ (Λ : Region), Covers E Λ → ¬Full Λ
'PlanarTiling.Paper.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.theorem2 (E : Region) (ht : Tile E) :
  ∃ Γ e t a S D, Covers E Γ ∧ HasPeriod Γ ∧ OrthogonalMap e ∧ Covers (⇑e '' E) (⇑e '' Γ) ∧ AxisForm (⇑e '' Γ) t a S D
'PlanarTiling.Paper.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.theorem1_sum :
  ∃ E,
    RectangleUnion E ∧
      Admissible E ∧
        (∃ Λ, Set.Countable Λ ∧ ∀ᵐ (x : Plane), PlanarTiling.multiplicity E Λ x = 1) ∧
          ∀ (Γ : Region),
            Set.Countable Γ →
              (∀ᵐ (x : Plane), PlanarTiling.multiplicity E Γ x = 1) →
                ¬∃ u v, det u v ≠ 0 ∧ ∀ p ∈ lattice u v, Period Γ p
'PlanarTiling.Paper.theorem1_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.theorem2_sum {E Λ : Region} (hb : Bornology.IsBounded E)
  (hm : MeasureTheory.NullMeasurableSet E MeasureTheory.volume) (hp : 0 < MeasureTheory.volume E) (hc : Set.Countable Λ)
  (hs : ∀ᵐ (x : Plane), PlanarTiling.multiplicity E Λ x = 1) :
  ∃ Γ e t a S D,
    Set.Countable Γ ∧
      (∀ᵐ (x : Plane), PlanarTiling.multiplicity E Γ x = 1) ∧
        HasPeriod Γ ∧ OrthogonalMap e ∧ Covers (⇑e '' E) (⇑e '' Γ) ∧ AxisForm (⇑e '' Γ) t a S D
'PlanarTiling.Paper.theorem2_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.proposition41 (E : Region) (ht : Tile E) :
  ∃ e T A I,
    ∃ (_ : Finite I),
      ∃ B U,
        OrthogonalMap e ∧
          0 < T ∧
            Covers (⇑e '' E) A ∧
              Shift.finiteAbscissae A T ∧
                A = ⋃ i, B i ∧
                  Pairwise (Function.onFun Disjoint B) ∧
                    ∀ (i : I),
                      Shift.DenseSites (B i) ∧
                        FLC (B i) ∧
                          Full (B i) ∧
                            MeasurableSet (U i) ∧
                              Project.Repeats (U i) T ∧
                                Shift.Solves (⇑e '' E) (Shift.lamp (B i)) (Shift.lamp (Shift.strip (U i)))
'PlanarTiling.Paper.proposition41' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.lemma121_ae {Ω A : Region} {U : Set ℝ} {T : ℝ} (ha : Admissible Ω) (hd : Shift.DenseSites A) (hl : FLC A)
  (ht : 0 < T) (hr : Shift.finiteAbscissae A T) (hu : ∀ᵐ (x : ℝ), x ∈ U ↔ x + T ∈ U)
  (he : ∀ᵐ (x : Plane), Shift.conv (Shift.lamp Ω) (Shift.lamp A) x = Shift.lamp (Shift.strip U) x) :
  ∃ A',
    Set.Countable A' ∧
      LocFinite A' ∧
        (∀ᵐ (x : Plane), Shift.conv (Shift.lamp Ω) (Shift.lamp A') x = Shift.lamp (Shift.strip U) x) ∧
          ∃ t, 0 < t ∧ Period A' (0, t) ∧ ∃ n, 0 < n ∧ 0 < ↑n * T ∧ ∃ s, Period A' (↑n * T, s)
'PlanarTiling.lemma121_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.proposition104 (Ω : Region) (ht : Tile Ω) :
  ∃ Γ e N,
    Covers Ω Γ ∧ OrthogonalMap e ∧ 0 < N ∧ FLC (Project.cols (⇑e '' Γ)) ∧ Project.Repeats (Project.cols (⇑e '' Γ)) N
'PlanarTiling.proposition104' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.fixedRegion_binary {E Γ : Region} {G b : Shift.Config} {L : AddSubgroup Plane} {s : Finset Plane}
  {v : Plane → Plane} {u w : Plane} (ha : Admissible E) (hl : LocFinite Γ) (hΓ : ∀ a ∈ L, Period Γ a)
  (hb : Shift.Binary b) (hs : Function.support b ⊆ Γ) (hc : Shift.Solves E b G) (ht : Shift.TargetPeriods L G)
  (hg : Shift.Binary G) (hz : Shift.piece b s v = 0) (hv : ∀ i ∈ s, v i ∈ L) (hnz : ∀ i ∈ s, v i ≠ 0)
  (hi : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0) (hu : u ∈ L) (hw : w ∈ L) (hd : det u w ≠ 0) :
  ∃ b', Shift.Binary b' ∧ Function.support b' ⊆ Γ ∧ Shift.Solves E b' G ∧ Shift.FullIn L b'
'PlanarTiling.Paper.fixedRegion_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.proposition131 (Ω : Region) (ht : Tile Ω) :
  ∃ e I,
    ∃ (_ : Finite I),
      ∃ H γ B,
        0 < H ∧
          (∀ (i j : I), i ≠ j → ∀ (q : ℚ), γ i - γ j ≠ ↑q) ∧
            (∀ (i : I), B i + (fun z => ↑H • z) '' Set.univ = B i) ∧
              Covers (⇑e '' Ω) (⋃ i, shearPoint (γ i) '' B i) ∧
                ∀ (i j : I), ∀ p ∈ B i, ∀ q ∈ B j, shearPoint (γ i) p = shearPoint (γ j) q → i = j ∧ p = q
'PlanarTiling.proposition131' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.separation.{u_1, u_2} {G : Type u_1} {I : Type u_2} [AddCommGroup G] {f : G → ℤ} (s : Finset I)
  (u : I → G) (w : I → ℤ) (hf : (Function.support f).Finite) (h : ∀ (x : G), ∑ i ∈ s, w i * f (x - u i) = 0) (c x : G) :
  ∑ i ∈ s with IsOfFinAddOrder (u i - c), w i * f (x - u i) = 0
'PlanarTiling.Paper.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.rectangles420 : ∃ B, CompactMasks.paperTile = ⋃ i, (B i).region
'PlanarTiling.CompactMasks.rectangles420' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.geometry :
  RectangleUnion CompactMasks.paperTile ∧
    Admissible CompactMasks.paperTile ∧ MeasureTheory.volume CompactMasks.paperTile = 1 / 105
'PlanarTiling.CompactMasks.geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.cyclic_level {q : ℕ} (hq : 0 < q) (B : List ℕ) (C : ℤ)
  (hu : ∀ r < q, ↑(List.count r (CompactMasks.cyclicSum q CompactMasks.S₀ B)) = C)
  (hv : ∀ r < q, ↑(List.count r (CompactMasks.cyclicSum q CompactMasks.S₁ B)) = C) : 14 ∣ C
'PlanarTiling.CompactMasks.cyclic_level' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.proposition31 {Λ : Region} {h : ℝ} (hc : Covers CompactMasks.paperTile Λ) (hf : Full Λ)
  (hp : Period Λ (0, h)) : ∃ z, ↑CompactMasks.D * h = 14 * ↑z
'PlanarTiling.CompactMasks.proposition31' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.rational_vertical {Λ : Region} {h : ℝ} (hc : Covers CompactMasks.paperTile Λ) (hf : Full Λ)
  (hp : Period Λ (0, h)) : ∃ q, h = ↑q
'PlanarTiling.CompactMasks.rational_vertical' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.no_flc_of_corners {Λ : Region} (hcorner : CompactMasks.IrrationalVertical)
  (hc : Covers CompactMasks.paperTile Λ) : ¬FLC Λ
'PlanarTiling.CompactMasks.no_flc_of_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.witness_of_cover_and_corners (exists_cover : ∃ A, Covers CompactMasks.paperTile A)
  (hcorner : CompactMasks.IrrationalVertical) :
  RectangleUnion CompactMasks.paperTile ∧
    Tile CompactMasks.paperTile ∧ ∀ (A : Region), Covers CompactMasks.paperTile A → ¬Full A
'PlanarTiling.CompactMasks.witness_of_cover_and_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.no_full {Λ : Region} (hc : Covers CompactMasks.paperTile Λ) : ¬Full Λ
'PlanarTiling.CompactMasks.no_full' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.proposition32 : CompactMasks.IrrationalVertical
'PlanarTiling.CompactMasks.proposition32' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.CompactMasks.corollary33 {Λ : Region} (hc : Covers CompactMasks.paperTile Λ) : ¬FLC Λ
'PlanarTiling.CompactMasks.corollary33' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.LiftTable.pointwise {E : ℤ → ℤ → ℤ → Prop} (he : Table.Good E) (x : Plane) :
  ∃! a, a ∈ LiftTable.centers E ∧ x - a ∈ CompactMasks.paperTile
'PlanarTiling.LiftTable.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.LiftTable.covers {E : ℤ → ℤ → ℤ → Prop} (he : Table.Good E) :
  Covers CompactMasks.paperTile (LiftTable.centers E)
'PlanarTiling.LiftTable.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Table.lemma21 : Table.Good Table.Entry
'PlanarTiling.Table.lemma21' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.lemma21 : ∃ D, Table.FiniteModel.Partitions D
'PlanarTiling.Paper.lemma21' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.lemma71 {E D : Region} {G b : Shift.Config} {s : Finset Plane} (ha : Admissible E)
  (hD : Set.Finite D) (hb : Shift.Binary b) (hs : Function.support b ⊆ Paper.cosets D) (hc : Shift.Solves E b G)
  (ht : ∀ a ∈ Average.General.grid, ∀ᵐ (x : Plane), G (x + a) = G x)
  (hz : ∀ x ∈ Paper.cosets D, Shift.piece b s Neg.neg x = 0) (hv : ∀ u ∈ s, u ∈ Average.General.grid)
  (hnz : ∀ u ∈ s, u ≠ 0) (hsize : 2 ≤ s.card) (hi : ∀ u ∈ s, ∀ v ∈ s, v ≠ u → det u v ≠ 0) :
  ∃ g, Shift.Binary g ∧ Function.support g ⊆ Paper.cosets D ∧ Shift.Solves E g G ∧ Shift.FullIn Average.General.grid g
'PlanarTiling.Paper.lemma71' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.pointwise420 (x : Plane) : ∃! a, a ∈ Paper.tilingSet420 ∧ x - a ∈ CompactMasks.paperTile
'PlanarTiling.Paper.pointwise420' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.cover420 : Covers CompactMasks.paperTile Paper.tilingSet420
'PlanarTiling.Paper.cover420' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.tile420 : Tile CompactMasks.paperTile
'PlanarTiling.Paper.tile420' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.two_lattices420 : ∃ P, P.Realizes Paper.tilingSet420 ∧ P.Two
'PlanarTiling.Paper.two_lattices420' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper.witness420 :
  (∃ B, CompactMasks.paperTile = ⋃ i, (B i).region) ∧
    SharpExample CompactMasks.paperTile ∧ ∀ (Λ : Region), Covers CompactMasks.paperTile Λ → ¬FLC Λ
'PlanarTiling.Paper.witness420' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Vague.lemma71_sequence {A Ω : Region} {D : ℕ → Region} (ha : Admissible Ω) (hA : Covers Ω A)
  (hc : ∀ (n : ℕ), Covers Ω (D n))
  (ht : Filter.Tendsto (fun i => Vague.count (D i)) Filter.atTop (nhds (Vague.count A))) :
  ∃ m σ,
    Sites.Tracks Filter.atTop A D m ∧
      StrictMono σ ∧
        Sites.Clean Filter.atTop (m ∘ σ) ∧
          ∃ d,
            d ≠ 0 ∧
              (∀ (z : Plane),
                  det d z = 0 →
                    ∀ᵐ (x : Plane),
                      ∀ (k : Sites.Colors Filter.atTop (m ∘ σ)),
                        Shift.conv (Shift.lamp Ω) (Shift.lamp (Vague.classSet (Sites.color Filter.atTop (m ∘ σ)) k)) x =
                          Shift.conv (Shift.lamp Ω) (Shift.lamp (Vague.classSet (Sites.color Filter.atTop (m ∘ σ)) k))
                            (x + z)) ∧
                ∀ (s : Finset ↑A),
                  ∀ᶠ (n : ℕ) in Filter.atTop, ∀ a ∈ s, ∀ b ∈ s, det d (m (σ n) a - ↑a - (m (σ n) b - ↑b)) = 0
PlanarTiling.Sites.lemma71.{u_1} {X : Type u_1} {l : Filter X} {B : X → Region} {A Ω : Region} {m : X → ↑A → Plane}
  [l.NeBot] (H : Sites.Tracks l A B m) (ha : Admissible Ω) (hc : ∀ᶠ (n : X) in l, Covers Ω (B n))
  (he : Sites.Clean l m) :
  ∃ d,
    d ≠ 0 ∧
      Sites.ParallelPaint Ω (Sites.color l m) d ∧
        ∀ (s : Finset ↑A), ∀ᶠ (n : X) in l, ∀ a ∈ s, ∀ b ∈ s, det d (m n a - ↑a - (m n b - ↑b)) = 0
PlanarTiling.Sites.finite_lines {Ω : Region} (ha : Admissible Ω) (R : ℝ) :
  ∃ t, ∀ p ∈ Sites.short Ω R, ∃ L ∈ t, L.Contains p
PlanarTiling.Sites.finite_radial {Ω : Region} {d : Plane} (ha : Admissible Ω) (R : ℝ) (hd : d ≠ 0) :
  {p | p ∈ Sites.short Ω R ∧ det d p = 0}.Finite
PlanarTiling.Sites.finite_split {Ω : Region} (ha : Admissible Ω) :
  ∃ D, (∀ d ∈ D, d ≠ 0) ∧ ∀ (d : Plane), Sites.Splits Ω d → ∃ e ∈ D, det e d = 0
PlanarTiling.Project.lemma81_splitting.{u_1} {Ω A : Region} {K : Type u_1} {c : ↑A → K} (ha : Admissible Ω)
  (hc : Covers Ω A) (hp : Sites.ParallelPaint Ω c Project.axis) (hm : Sites.Mixed c) :
  LocFinite (Project.cols A) ∧
    LocFinite {t | ∃ a ∈ Project.cols A, ∃ b ∈ Project.cols A, b ∉ Project.component Ω (Project.cols A) a ∧ t = a - b}
PlanarTiling.Project.lemma82_ae {Ω : Region} (ha : Admissible Ω) :
  (∀ (A : Region),
      Covers Ω A →
        ∀ b ∈ Project.cols A,
          Project.Isolated Ω (Project.cols A) b ∨
            Project.component Ω (Project.cols A) b ∈ Project.Large Ω (Project.cols A)) ∧
    (∃ t, Project.ColumnPeriod Ω t) ∧
      (Project.SomeColumn Ω → ∃ a, Project.UniformHeight Ω a) ∧
        ∃ n,
          ∀ (A : Region),
            Covers Ω A → (Project.Large Ω (Project.cols A)).Finite ∧ (Project.Large Ω (Project.cols A)).ncard ≤ n
PlanarTiling.Project.cor83_ae {A Ω : Region} (ha : Admissible Ω) (hc : Covers Ω A)
  (h : Project.TwoLong Ω (Project.cols A)) : FLC (Project.cols A)
PlanarTiling.Project.lemma84_period {A Ω : Region} {b : ℝ} {e : Change} {v : Plane} (ha : Admissible Ω)
  (hs : Project.SomeColumn Ω) (hc : Covers Ω A) (hi : Project.Isolated (⇑e '' Ω) (Project.cols (⇑e '' A)) b)
  (hv : v.1 ≠ 0) (hr : Period {p | p ∈ A ∧ (e p).1 = b} v) :
  ∃ q, |v.1| / MeasureTheory.volume.real (Project.foot Ω) = ↑q
PlanarTiling.Vague.lemma91 {Ω : Region} {f : Shift.Config} (hf : FLC (Function.support f)) (hb : Shift.Limited f)
  (hn : f ≠ 0) (ha : Admissible Ω) :
  ((∀ᵐ (x : Plane), Shift.conv (Shift.lamp Ω) f x = 0) → (∃ H, H ≠ 0 ∧ Shift.act H f = 0) ∧ Shift.ProductZero f) ∧
    (Shift.ProductZero f → Vague.Minimal f → Shift.Structured f)
PlanarTiling.Frequency.lemma101_measure {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsLocallyFiniteMeasure μ]
  {p g : Frequency.Signal} {c : ℂ} (hg : ∃ᵐ (x : ℝ), g x ≠ 0)
  (hs : ∃ S, Bornology.IsBounded S ∧ ∀ᵐ (x : ℝ), x ∉ S → g x = 0) (hp : Frequency.PhaseOn μ p)
  (hu : Frequency.massBound μ) (hd : FLC μ.support) (hn : μ.support.Nonempty)
  (he : Frequency.IntegralConstant μ p g c) : ∃ t, 0 < t ∧ ∃ D, D.Finite ∧ Frequency.OnGrid μ.support D t
PlanarTiling.Frequency.lemma101_table {h : ℝ} {D : Set ℝ} {g : Frequency.Signal} (hg : ∃ᵐ (x : ℝ), g x ≠ 0)
  (hs : ∃ S, Bornology.IsBounded S ∧ ∀ᵐ (x : ℝ), x ∉ S → g x = 0) (ht : 0 < h) (hd : D.Finite) :
  ∃ E,
    (∀ z ∈ E, ‖z‖ = 1) ∧
      ∀ (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsLocallyFiniteMeasure ν] (q : Frequency.Signal),
        Frequency.PhaseOn ν q →
          Frequency.massBound ν →
            Frequency.OnGrid ν.support D h →
              ∀ (d : ℂ),
                Frequency.IntegralConstant ν q g d →
                  ∃ A, ∀ (x : ℝ) (k : ℤ), Frequency.polar ν q (x + ↑k * h) = ∑ z ∈ E, A x z * z ^ k
PlanarTiling.Frequency.lemma102_measure {h : ℝ} {P D : Set ℝ} {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsLocallyFiniteMeasure μ] {p : Frequency.Signal} {c : ℂ}
  (hm : MeasureTheory.NullMeasurableSet P MeasureTheory.volume) (hb : Bornology.IsBounded P)
  (hn : 0 < MeasureTheory.volume P) (ht : 0 < h) (hd : D.Finite) (hw : Frequency.OnGrid μ.support D h)
  (hp : Frequency.PhaseOn μ p) (hu : Frequency.massBound μ) (he : Frequency.IntegralConstant μ p (Frequency.lit P) c) :
  ∃ d J x f,
    0 < d ∧
      Frequency.Apart f (h / ↑d) ∧
        Frequency.OnGrid μ.support (Set.range f) (h / ↑d) ∧
          (∀ (j : J),
              ∃ a, Frequency.IntegralConstant μ ((Frequency.line (f j) (h / ↑d)).indicator p) (Frequency.lit P) a) ∧
            ((∃ m, MeasureTheory.volume.real P / (h / ↑d) = ↑m) ∨
              ∀ (x : ℝ), Filter.Tendsto (Frequency.cesaro (Frequency.polar μ p) (h / ↑d) x) Filter.atTop (nhds 0))
PlanarTiling.Frequency.lemma103_integral {b : ℝ} {P : Set ℝ} {n : ℕ} {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsLocallyFiniteMeasure μ] (hm : MeasureTheory.NullMeasurableSet P MeasureTheory.volume)
  (hs : Bornology.IsBounded P) (hp : 0 < MeasureTheory.volume P) (hl : LocFinite μ.support) (ht : Frequency.massBound μ)
  (he : ∀ᵐ (x : ℝ), ∫ (y : ℝ), Project.light P (x - y) ∂μ = 1) (hb : 0 < b)
  (hr : ∃ q, b / MeasureTheory.volume.real P = ↑q) (hk : 0 < n)
  (hf : FLC (Frequency.signedSupport (Frequency.signedDiff μ b n))) : ∃ D, D.Finite ∧ Frequency.OnGrid μ.support D b
PlanarTiling.LiftTable.grid_inter : LiftTable.grid false ∩ LiftTable.grid true = Set.range fun n => (0, ↑n)
PlanarTiling.CompactMasks.gap_period {Λ : Region} (hc : Covers CompactMasks.paperTile Λ) (B : CompactMasks.Window Λ) :
  ∃ r, Period Λ (0, CompactMasks.rightMark r - CompactMasks.leftMark r)
PlanarTiling.Paper420.example420 :
  (∃ B, CompactMasks.paperTile = ⋃ i, (B i).region) ∧
    Admissible CompactMasks.paperTile ∧
      MeasureTheory.volume CompactMasks.paperTile = 1 / 105 ∧
        Set.Countable Paper.tilingSet420 ∧
          (∀ (x : Plane), ∃! a, a ∈ Paper.tilingSet420 ∧ x - a ∈ CompactMasks.paperTile) ∧
            ∀ (Γ : Region),
              Set.Countable Γ →
                (∀ᵐ (x : Plane), PlanarTiling.multiplicity CompactMasks.paperTile Γ x = 1) →
                  ¬∃ u v, det u v ≠ 0 ∧ ∀ p ∈ lattice u v, Period Γ p
'PlanarTiling.Paper420.example420' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper420.many_classes420 {n : ℕ} {a u v : Fin n → Plane} (hd : ∀ (i : Fin n), det (u i) (v i) ≠ 0)
  (hc : Covers CompactMasks.paperTile (cosets a u v)) :
  2 ≤ (Set.range fun i => rationalSpan (lattice (u i) (v i))).ncard
'PlanarTiling.Paper420.many_classes420' depends on axioms: [propext, Classical.choice, Quot.sound]
PlanarTiling.Paper420.min_classes420 : IsLeast (classCounts CompactMasks.paperTile) 2
'PlanarTiling.Paper420.min_classes420' depends on axioms: [propext, Classical.choice, Quot.sound]
```
