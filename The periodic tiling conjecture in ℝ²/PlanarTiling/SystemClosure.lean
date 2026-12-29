import PlanarTiling.MeasurableColumns

/-! Preliminaries to Lemma 11.1. Passing to the full translation
orbit only needs a compact interval of horizontal remainders. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
variable {F : Set Region} {D U : Set ℝ} {t h : ℝ}
variable {n : ℕ} {w : Plane → Fin n}

def LimitClosed (F : Set Region) : Prop :=
  ∀ {X : Type} (u : Ultrafilter X) (C : X → Region), (∀ i, C i ∈ F) →
    Sites.limit (u : Filter X) C ∈ F

structure AllMoves (F : Set Region) : Prop where
  closed : LimitClosed F
  move : ∀ A ∈ F, ∀ q, recenter A q ∈ F

def GridMoves (F : Set Region) (t : ℝ) : Prop :=
  ∀ A ∈ F, ∀ q ∈ Shift.stripGroup t, recenter A q ∈ F

def translates (F : Set Region) := {B | ∃ A ∈ F, ∃ q, B = recenter A q}

theorem recenter_again (A : Region) (p q : Plane) :
    recenter (recenter A p) q = recenter A (p+q) := by
  rw [recenter,recenter,recenter,image_image]
  simp only [sub_sub]

theorem translate_mem (h : A ∈ F) : A ∈ translates F :=
  ⟨A,h,0,by simp [recenter]⟩

theorem recenter_limit {X : Type} {l : Filter X} {q : X → Plane}
    (C : X → Region) (hq : Tendsto q l (𝓝 p)) :
    Sites.limit l (fun i => recenter (C i) (q i)) = recenter (Sites.limit l C) p := by
  ext z
  constructor
  · rintro ⟨v,hv,ht⟩
    refine ⟨z+p,⟨fun i => v i + q i,?_,ht.add hq⟩,add_sub_cancel_right _ _⟩
    filter_upwards [hv] with i hi
    obtain ⟨a,ha,e⟩ := hi
    rwa [← e,sub_add_cancel]
  rintro ⟨a,⟨v,hv,ht⟩,rfl⟩
  exact ⟨fun i => v i-q i,hv.mono fun i hi => ⟨_,hi,rfl⟩,ht.sub hq⟩

theorem GridMoves.reduce (h : GridMoves F t) (ht : 0 < t) (hb : B ∈ translates F) :
    ∃ A ∈ F, ∃ z ∈ Icc 0 t, B = recenter A (z,0) := by
  obtain ⟨A,hA,q,rfl⟩ := hb
  obtain ⟨k,hk,_⟩ := Strip.offset_unique ht q.1
  let u : Plane := (-(k*t),q.2)
  have hu : u ∈ Shift.stripGroup t := Shift.strip_mem.mpr ⟨-k,by simp [u]⟩
  refine ⟨_,h A hA _ hu,q.1+k*t,Ico_subset_Icc_self hk,?_⟩
  rw [recenter_again,show u+(q.1+k*t,0) = q by
    ext <;> simp only [u,Prod.fst_add,Prod.snd_add] <;> ring]

theorem all_moves (hc : LimitClosed F) (hs : GridMoves F t) (ht : 0 < t) :
    AllMoves (translates F) := by
  constructor
  · intro X u C h
    choose D hD z hz he using fun i => hs.reduce ht (h i)
    obtain ⟨x,_,hx⟩ := compact_limit isCompact_Icc u z (Eventually.of_forall hz)
    have hp : Tendsto (fun i => (z i,(0:ℝ))) (u : Filter X) (𝓝 (x,0)) :=
      hx.prodMk_nhds tendsto_const_nhds
    rw [funext he,recenter_limit D hp]
    exact ⟨_,hc u D hD,_,rfl⟩
  rintro _ ⟨A,ha,p,rfl⟩ q
  exact ⟨A,ha,p+q,recenter_again _ _ _⟩

theorem AllMoves.meet (h : AllMoves F) {G : Set Region} (hg : ClosedFamily G) :
    ClosedFamily (F ∩ G) := by
  refine ⟨fun A ha => hg.finite A ha.2,?_,?_⟩
  · intro X u C hc
    exact ⟨h.closed u C (fun i => (hc i).1),hg.closed u C (fun i => (hc i).2)⟩
  exact fun A ha q he => ⟨h.move A ha.1 q,hg.shift A ha.2 q he⟩

end PlanarTiling.Project
