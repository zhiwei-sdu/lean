import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Statements of the two main theorems, and their logical consequences.
The measure on pairs is product Lebesgue measure. A null-measurable set
need not itself be Borel. All period identities are pointwise. -/

noncomputable section
open MeasureTheory Set
namespace PlanarTiling

abbrev Plane := ℝ × ℝ
abbrev Region := Set Plane

def Admissible (Ω : Region) : Prop :=
  Bornology.IsBounded Ω ∧ NullMeasurableSet Ω volume ∧ 0 < volume Ω

def Covers (Ω Λ : Region) : Prop :=
  Λ.Countable ∧ ∀ᵐ x ∂(volume : Measure Plane), ∃! a : Plane, a ∈ Λ ∧ x - a ∈ Ω

def Tile (Ω : Region) : Prop := Admissible Ω ∧ ∃ Λ, Covers Ω Λ

def Period (Λ : Region) (v : Plane) : Prop :=
  ∀ x, x ∈ Λ ↔ x + v ∈ Λ

def HasPeriod (Λ : Region) : Prop := ∃ v, v ≠ 0 ∧ Period Λ v

def det (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

def Full (Λ : Region) : Prop :=
  ∃ u v, det u v ≠ 0 ∧ Period Λ u ∧ Period Λ v

def lattice (u v : Plane) : Region :=
  {x | ∃ a b : ℤ, x = a • u + b • v}

theorem Period.add {Λ : Region} {u v : Plane} (hu : Period Λ u) (hv : Period Λ v) :
    Period Λ (u + v) := by
  intro x
  rw [← add_assoc]
  exact (hu x).trans (hv (x + u))

theorem Period.neg {Λ : Region} {v : Plane} (hv : Period Λ v) :
    Period Λ (-v) := by
  intro x
  simpa only [neg_add_cancel_right] using (hv (x + -v)).symm

theorem Period.int_mul {Λ : Region} {v : Plane} (hv : Period Λ v) (n : ℤ) :
    Period Λ (n • v) := by
  induction n using Int.induction_on with
  | zero => simp [Period]
  | succ i ih => simpa only [add_zsmul, one_zsmul] using ih.add hv
  | pred i ih => simpa only [sub_eq_add_neg, add_zsmul, neg_zsmul, one_zsmul] using ih.add hv.neg

theorem full_iff_lattice (Λ : Region) :
    Full Λ ↔ ∃ u v, det u v ≠ 0 ∧ ∀ x ∈ lattice u v, Period Λ x := by
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    refine ⟨u, v, h, ?_⟩
    rintro _ ⟨a, b, rfl⟩
    exact (hu.int_mul a).add (hv.int_mul b)
  · rintro ⟨u, v, h, hl⟩
    exact ⟨u, v, h, hl u ⟨1, 0, by simp⟩, hl v ⟨0, 1, by simp⟩⟩

/-- The same first generator u and the same perpendicular component w for
each lattice. In orthonormal coordinates these are (0,t) and (N,0).
There is one index per coset. Equal shears may be grouped to recover Dᵢ. -/
structure Presentation where
  n : ℕ
  positive : 0 < n
  u : Plane
  w : Plane
  orthogonal : u.1 * w.1 + u.2 * w.2 = 0
  independent : det u w ≠ 0
  offset : Fin n → Plane
  shear : Fin n → ℝ

def Presentation.other (P : Presentation) (i : Fin P.n) : Plane :=
  P.w + P.shear i • P.u

def Presentation.point (P : Presentation) (q : Fin P.n × ℤ × ℤ) : Plane :=
  P.offset q.1 + q.2.1 • P.u + q.2.2 • P.other q.1

def Presentation.Realizes (P : Presentation) (Λ : Region) : Prop :=
  Function.Injective P.point ∧ Λ = range P.point

def Presentation.Two (P : Presentation) : Prop :=
  ∃ L K : Region, L ≠ K ∧ range (fun i => lattice P.u (P.other i)) = {L, K}

theorem Presentation.full_rank (P : Presentation) (i : Fin P.n) :
    det P.u (P.other i) ≠ 0 := by
  have h : det P.u (P.other i) = det P.u P.w := by
    simp only [det, other, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h]
  exact P.independent

theorem Presentation.common (P : Presentation) : Period (range P.point) P.u := by
  intro x
  constructor
  · rintro ⟨⟨i, a, b⟩, rfl⟩
    refine ⟨(i, a+1, b), ?_⟩
    simp only [point, add_zsmul, one_zsmul]
    ac_rfl
  · rintro ⟨⟨i, a, b⟩, h⟩
    refine ⟨(i, a-1, b), add_right_cancel (b := P.u) ?_⟩
    rw [← h]
    simp only [point, sub_zsmul, one_zsmul]
    abel

theorem Presentation.nonzero (P : Presentation) : P.u ≠ 0 := by
  intro h
  apply P.independent
  simp [det, h]

theorem Presentation.Realizes.hasPeriod {P : Presentation} {Λ : Region}
    (h : P.Realizes Λ) : HasPeriod Λ := by
  exact ⟨P.u, P.nonzero, h.2.symm ▸ P.common⟩

def Quadratic (x : ℝ) : Prop :=
  ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 2

def RectangleUnion (Ω : Region) : Prop :=
  ∃ n : ℕ, ∃ a b c d : Fin n → ℝ,
    (∀ i, a i < b i ∧ c i < d i ∧ Quadratic (a i) ∧ Quadratic (b i) ∧
          Quadratic (c i) ∧ Quadratic (d i)) ∧
    Ω = ⋃ i, (Ico (a i) (b i)) ×ˢ (Ico (c i) (d i))

/-- These are propositions to prove, not axioms. -/
def TheoremA : Prop :=
  ∀ Ω, Tile Ω → ∃ Λ, Covers Ω Λ ∧ ∃ P : Presentation, P.Realizes Λ

def SharpExample (Ω : Region) : Prop :=
  Admissible Ω ∧ RectangleUnion Ω ∧ volume Ω = 1 / 105 ∧
  (∃ Λ, Covers Ω Λ ∧ ∃ P : Presentation, P.Realizes Λ ∧ P.Two) ∧
  ∀ Λ, Covers Ω Λ → ¬ Full Λ

def TheoremB : Prop := ∃ Ω, SharpExample Ω

def Problem184 : Prop := ∀ Ω, Tile Ω → ∃ Λ, Covers Ω Λ ∧ Full Λ

def Problem209 : Prop :=
  ∀ Ω, Tile Ω → ∃ Λ, Covers Ω Λ ∧ ∃ n : ℕ, ∃ d u v : Fin n → Plane,
    (∀ i, det (u i) (v i) ≠ 0) ∧
    Λ = ⋃ i, (fun x => d i + x) '' lattice (u i) (v i)

theorem A_implies_209 (h : TheoremA) : Problem209 := by
  intro Ω hΩ
  obtain ⟨Λ, hc, P, _, rfl⟩ := h Ω hΩ
  refine ⟨_, hc, P.n, P.offset, fun _ => P.u, P.other, P.full_rank, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨i, a, b⟩, rfl⟩
    exact mem_iUnion.mpr ⟨i, _, ⟨a, b, rfl⟩, by simp [Presentation.point, add_assoc]⟩
  · intro hx
    obtain ⟨i, _, ⟨a, b, rfl⟩, rfl⟩ := mem_iUnion.mp hx
    exact ⟨(i, a, b), by simp [Presentation.point, add_assoc]⟩

theorem B_refutes_184 (h : TheoremB) : ¬ Problem184 := by
  obtain ⟨Ω, had, _, _, ⟨Λ, hc, _⟩, bad⟩ := h
  intro hp
  obtain ⟨Γ, hg, hf⟩ := hp Ω ⟨had, Λ, hc⟩
  exact bad Γ hg hf

/- In the plane the number of independent periods is 0, 1 or 2. -/
open Classical in
def periodRank (Λ : Region) : ℕ :=
  if Full Λ then 2 else if HasPeriod Λ then 1 else 0

def ranks (Ω : Region) : Set ℕ := {r | ∃ Λ, Covers Ω Λ ∧ periodRank Λ = r}
def bestRanks : Set ℕ := {r | ∃ Ω, Tile Ω ∧ IsGreatest (ranks Ω) r}

theorem greatest_rank_exists {Ω : Region} (ht : Tile Ω) :
    ∃ r, IsGreatest (ranks Ω) r := by
  classical
  have hb : ∀ r ∈ ranks Ω, r ≤ 2 := by
    rintro _ ⟨Γ, _, rfl⟩
    unfold periodRank
    split
    · exact le_rfl
    · split <;> decide
  by_cases h₂ : 2 ∈ ranks Ω
  · exact ⟨2, h₂, fun _ hr => hb _ hr⟩
  have b₁ : ∀ r ∈ ranks Ω, r ≤ 1 := by
    intro r hr
    have ne : r ≠ 2 := fun e => h₂ (e ▸ hr)
    have := hb r hr
    omega
  by_cases h₁ : 1 ∈ ranks Ω
  · exact ⟨1, h₁, fun _ hr => b₁ _ hr⟩
  have eq : ∀ r ∈ ranks Ω, r = 0 := by
    intro r hr
    have ne : r ≠ 1 := fun e => h₁ (e ▸ hr)
    have := b₁ r hr
    omega
  obtain ⟨Λ, hΛ⟩ := ht.2
  have hm : periodRank Λ ∈ ranks Ω := ⟨Λ, hΛ, rfl⟩
  exact ⟨0, (eq _ hm) ▸ hm, fun _ hr => le_of_eq (eq _ hr)⟩

/-- Equation (1.2) as an attained minimum of attained maxima. -/
theorem sharp_identity (hA : TheoremA) (hB : TheoremB) : IsLeast bestRanks 1 := by
  classical
  constructor
  · obtain ⟨Ω, had, _, _, ⟨Λ, hc, P, hp, _⟩, bad⟩ := hB
    refine ⟨Ω, ⟨had, Λ, hc⟩, ⟨Λ, hc, ?_⟩, ?_⟩
    · simp [periodRank, bad Λ hc, hp.hasPeriod]
    · rintro _ ⟨Γ, hg, rfl⟩
      simp only [periodRank, if_neg (bad Γ hg)]
      split <;> decide
  · rintro r ⟨Ω, hΩ, _, hmax⟩
    obtain ⟨Λ, hc, P, hp⟩ := hA Ω hΩ
    have hle : periodRank Λ ≤ r := hmax ⟨Λ, hc, rfl⟩
    exact le_trans (by simp only [periodRank, if_pos hp.hasPeriod]; split <;> decide) hle

end PlanarTiling
