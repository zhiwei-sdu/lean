import PlanarTiling.ReflectSection

/-! Two copies on a fixed vertical line. If the first column's
height set tiles the section used by the second copy, reflecting
that height set forces a positive-measure collision. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

theorem level_meas (hm : MeasurableSet Ω) (x : ℝ) : MeasurableSet (levels Ω x) :=
  hm.preimage (measurable_const.prodMk measurable_id)

theorem reflection_conflict (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hc : Covers Ω A) (hp : Repeats (levels A b) t) (ht : 0 < t)
    (hx : x ∈ foot Ω) (he : ∀ᵐ y : ℝ ∂volume, Typical Ω A (x+b,y))
    (ha' : a ∈ cols A) (hn : a ≠ b)
    (hs : Sections (levels Ω (x+b-a)) (levels A b)) : False := by
  obtain ⟨⟨u,q⟩,hq,hu⟩ := ha'
  change u = a at hu
  subst u
  have hl := (level_flc ha hc b).localfinite
  letI := hl.countable.to_subtype
  have h₁ := hs.reverse (level_meas hm _) hl ht hp
  have h₂ := (measurePreserving_sub_right volume q).quasiMeasurePreserving.ae h₁
  have h₃ : ∀ᵐ y : ℝ ∂volume, ∀ z : ↥(levels A b), Typical Ω A (x+b,y+z.val) := by
    apply ae_all_iff.mpr
    intro z
    simpa only [sub_neg_eq_add] using
      (measurePreserving_sub_right volume (-z.val)).quasiMeasurePreserving.ae he
  obtain ⟨y,hy,⟨z,hz,hz'⟩,hy'⟩ := ((foot_iff.mp hx).and_eventually (h₂.and h₃)).exists
  have h₄ : (x+b,y+z) - (b,z) ∈ Ω := by
    change (x+b-b,y+z-z) ∈ Ω
    simpa only [add_sub_cancel_right] using hy
  have h₅ : (x+b,y+z) - (a,q) ∈ Ω := by
    change (x+b-a,y+z-q) ∈ Ω
    rw [add_sub_right_comm y z q]
    exact hz'
  exact hn (congrArg Prod.fst ((hy' ⟨z,hz⟩).2.2.unique ⟨hq,h₅⟩ ⟨hz,h₄⟩))

def Fills (Ω : Region) (Z : Set ℝ) := ∀ᵐ x ∂volume,
  x ∈ foot Ω → Sections (levels Ω x) Z

theorem Block.fills (h : Block Ω (cols A) S) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) (hb : Extreme S b)
    (ht : 0 < t) (hp : Repeats (levels A b) t) : Fills Ω (levels A b) := by
  let Q := fun x => x ∈ foot Ω ∧ ¬Sections (levels Ω x) (levels A b)
  have hq : ¬ ∃ᵐ x ∂volume, Q x := by
    intro hh
    have hS := (hc.1.image Prod.fst).mono h.1
    have hB : Bornology.IsBounded {x | Q x} :=
      (foot_bounded ha).subset fun _ hx => hx.1
    obtain ⟨x,⟨⟨hx,hn⟩,ho⟩,he⟩ := ((hb.first hS hB hh).and_eventually
      (line_typical hm hc b)).exists
    apply hn
    refine alone_section h hb.1 hx ?_ he
    intro a ha' hne hy
    have hs : Sections (levels Ω (x+b-a)) (levels A b) :=
      by_contra fun h' => ho _ ha' hne ⟨hy,h'⟩
    exact reflection_conflict ha hm hc hp ht hx he (h.1 ha') hne hs
  filter_upwards [not_frequently.mp hq] with x hx hx'
  exact by_contra fun hn => hx ⟨hx',hn⟩

end PlanarTiling.Project
