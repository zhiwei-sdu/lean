import PlanarTiling.TraceTest

/-! The maximal colours in the finite-projection-difference branch
have first differences of finite local complexity. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise
variable {D : Set ℝ} {X : Type} {C : X → Region} {u : Ultrafilter X} {l : Filter X}
  {m : X → ↥A → Plane} {f : Plane → K} {g : X → Plane → K}
variable {n : ℕ} {w : Plane → Fin n}
open Shift
variable {k : K} {r s : X → Plane} {P : Pol}
variable {e : Change} {t : ℝ}
variable {G : Type} [AddCommGroup G] {π : Plane →+ G}

theorem coherent_motion [l.NeBot] (H : Tracks l A C m) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : ∀ n, Covers Ω (C n)) (he : Clean l m)
    (hl : LocFinite D) (hs : ∀ n, cols (C n) - cols (C n) ⊆ D) :
    Coherent Ω (color l m) := by
  obtain ⟨d,_,hp,ht⟩ := limiting_displacements H ha (Eventually.of_forall hc) he
  by_cases hd : d.1 = 0
  · apply (coherent_iff hm (H.covers ha (Eventually.of_forall hc))).mpr
    intro z hz
    exact hp z (by rw [det,hd,(axis_zero _).mp hz,zero_mul,mul_zero,sub_zero])
  intro a b _
  apply color_eq.mpr
  filter_upwards [ht a b,track_difference H hl hs a b] with n hn he'
  have hx : (error m n a-error m n b).1 = 0 := by
    simp only [error,Prod.fst_sub]
    linarith
  rw [det,hx,mul_zero,sub_zero] at hn
  exact sub_eq_zero.mp (Prod.ext hx ((mul_eq_zero.mp hn).resolve_left hd))

theorem marked_flc (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hl : LocFinite D) (hs : cols A - cols A ⊆ D)
    (hN : MaxMarks Ω D R n) (hw : Marked Ω A R w)
    (ht : ColumnPeriod Ω t) (i : Fin n) :
    FLC (support (act (delta (0,t)) (lamp (tagSet A w i)))) := by
  letI : NeZero n := ⟨hN.2.1.ne'⟩
  apply LocalImages.flc
  let V := fun B (g : Plane → Fin n) => cols B - cols B ⊆ D ∧ Marked Ω B R g
  apply images_of_traces ha hc (V := V) (fun q => ⟨differences_recenter hs q,hw.recenter q⟩)
  intro Y u C g hc' hV m f H h
  have hs' := fun j => (hV j).1
  have hf := h.marked H ha hc' hl hs' (fun j => (hV j).2)
  have hc'' := limit_cover ha hc' u
  have hsep := hN.separate ha hm hc'' (limit_differences H hl hs') hf
  have hg := coherent_motion H ha hm hc' (clean_ultra u m) hl hs'
  intro r s hr hu
  exact matching_vertical ha hm hc'' ht (dvd_refl _) hf.1 hg hsep hr hu

end PlanarTiling.Project
