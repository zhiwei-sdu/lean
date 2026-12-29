import PlanarTiling.TraceColumn

/-! At most one displacement class with a specified label is
visible to an operator divisible by the chosen period difference. -/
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

theorem matching_traces (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hc : Covers Ω A) (ht : ColumnPeriod (e '' Ω) t)
    (hd : delta (e.symm (0,t)) ∣ P)
    (hf : Coherent (e '' Ω) (fun a : ↥(e '' A) => f (e.symm a.val)))
    (hg : Coherent (e '' Ω) (color l m ∘ pullSite e A))
    (hs : Separate (e '' Ω) (e '' A) (fun z => f (e.symm z)))
    (hr : act P (lamp (traceSet l m r f k)) ≠ 0)
    (hu : act P (lamp (traceSet l m s f k)) ≠ 0) :
    ∀ᶠ n in l, r n = s n := by
  obtain ⟨a,ha₁,ha₂,ha₃⟩ := trace_witness ha hm hc ht hd hf hg hr
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := trace_witness ha hm hc ht hd hf hg hu
  have he := hs a b (ha₁.trans hb₁.symm) ha₂ hb₂
  have h := hg.on_component (measurable_change hm e) (Change.admissible e ha) he
  filter_upwards [color_eq.mp h,ha₃,hb₃] with n hn h₁ h₂
  exact h₁.symm.trans (hn.trans h₂)

theorem matching_vertical (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hc : Covers Ω A) (ht : ColumnPeriod Ω t) (hd : delta (0,t) ∣ P)
    (hf : Coherent Ω (fun a : ↥A => f a.val)) (hg : Coherent Ω (color l m))
    (hs : Separate Ω A f)
    (hr : act P (lamp (traceSet l m r f k)) ≠ 0)
    (hu : act P (lamp (traceSet l m s f k)) ≠ 0) :
    ∀ᶠ n in l, r n = s n := by
  let e : Change := ContinuousLinearEquiv.refl ℝ Plane
  have he (B : Region) : e '' B = B := image_id B
  have h₁ : ColumnPeriod (e '' Ω) t := by rwa [he]
  have h₂ : Coherent (e '' Ω) (fun a : ↥(e '' A) => f (e.symm a.val)) := by
    rw [he,he]
    exact hf
  have h₃ : Coherent (e '' Ω) (color l m ∘ pullSite e A) := by
    intro a b hab
    rw [he] at hab
    exact hg (pullSite e A a) (pullSite e A b) hab
  have h₄ : Separate (e '' Ω) (e '' A) (fun z => f (e.symm z)) := by
    rw [he,he]
    exact hs
  exact matching_traces ha hm hc h₁ hd h₂ h₃ h₄ hr hu

theorem separate_of_one (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hn : ¬ TwoLong Ω (cols A)) (f : Plane → K) : Separate Ω A f := by
  intro a b _ ha' hb'
  have hT := (column_cases ha hm hc (col_mem a)).resolve_left ha'
  have hU := (column_cases ha hm hc (col_mem b)).resolve_left hb'
  have he : component Ω (cols A) a.val.1 = component Ω (cols A) b.val.1 :=
    by_contra fun h => hn ⟨_,hT,_,hU,h⟩
  rw [he]
  exact member_self _ (col_mem b)

end PlanarTiling.Project
