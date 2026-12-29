import PlanarTiling.SplitColumns

/-! Conjugating a splitting by an arbitrary invertible linear map.
In particular the direction found by Lemma 7.1 can be made vertical. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

def pullSite (e : Change) (A : Region) (a : ↥(e '' A)) : ↥A :=
  ⟨e.symm a.val,by
    obtain ⟨x,hx,he⟩ := a.property
    rwa [← he,e.symm_apply_apply]⟩

def pushSite (e : Change) (A : Region) (a : ↥A) : ↥(e '' A) :=
  ⟨e a.val,mem_image_of_mem _ a.property⟩

theorem pull_push (e : Change) (A : Region) (a : ↥A) :
    pullSite e A (pushSite e A a) = a := Subtype.ext (e.symm_apply_apply _)

theorem light_change (e : Change) (c : ↥A → K) (Ω : Region) (p : Plane) (k : K) :
    p ∈ lit (e '' Ω) (c ∘ pullSite e A) k ↔ e.symm p ∈ lit Ω c k := by
  constructor
  · rintro ⟨a,ha,v,hv,he⟩
    refine ⟨pullSite e A a,ha,?_⟩
    have he' := congrArg e.symm he
    rw [e.symm_apply_apply,map_sub] at he'
    exact he' ▸ hv
  rintro ⟨a,ha,hx⟩
  refine ⟨pushSite e A a,by rwa [comp_apply,pull_push],e.symm p-a.val,hx,?_⟩
  rw [map_sub,e.apply_symm_apply]
  rfl

theorem paint_change (e : Change) (c : ↥A → K) (Ω : Region) (p : Plane) (k : K) :
    paint (e '' Ω) (c ∘ pullSite e A) k p = paint Ω c k (e.symm p) := by
  have h := light_change e c Ω p k
  by_cases hx : e.symm p ∈ lit Ω c k
  · exact (Shift.lamp_on (h.mpr hx)).trans (Shift.lamp_on hx).symm
  exact (Shift.lamp_off (mt h.mp hx)).trans (Shift.lamp_off hx).symm

theorem rotate_paint (e : Change) (hd : d ≠ 0) (h : ParallelPaint Ω c d) :
    ParallelPaint (e '' Ω) (c ∘ pullSite e A) (e d) := by
  intro z hz
  have hn : e d ≠ 0 := fun h => hd (e.injective (h.trans (map_zero e).symm))
  obtain ⟨a,rfl⟩ := PlanarTiling.parallel hn hz
  have h₁ : det d (e.symm (a • e d)) = 0 := by
    rw [map_smul,e.symm_apply_apply,det_smul,det_self,mul_zero]
  filter_upwards [(Change.nulls e.symm).ae (h _ h₁)] with p hp k
  rw [paint_change,paint_change,map_add,hp]

theorem rotate_split (e : Change) (h : Splits Ω d) : Splits (e '' Ω) (e d) := by
  obtain ⟨hd,A,hc,c,⟨a,b,hne⟩,hp⟩ := h
  refine ⟨fun h => hd (e.injective (h.trans (map_zero e).symm)),_,Change.covers e hc,
    c ∘ pullSite e A,⟨pushSite e A a,pushSite e A b,?_⟩,rotate_paint e hd hp⟩
  rwa [comp_apply,comp_apply,pull_push,pull_push]

theorem orient_nonflc (ha : Admissible Ω) (hc : Covers Ω A) (hn : ¬ FLC A) :
    ∃ e : Change, Splits (e '' Ω) axis ∧
      ∃ B, Covers (e '' Ω) B ∧ LocFinite (cols B) := by
  obtain ⟨d,hs⟩ := split_of_nonflc ha hc hn
  obtain ⟨e,he⟩ := vertical_change hs.1
  have h := rotate_split e hs
  rw [he] at h
  exact ⟨e,h,split_columns (Change.admissible e ha) h⟩

end PlanarTiling.Project
