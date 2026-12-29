import PlanarTiling.SystemClosure

/-! Maximal markings restricted to a closed family. All
enlargements of the palette keep the original unlabelled set. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
variable {F : Set Region} {D U : Set ℝ} {t h : ℝ}
variable {n : ℕ} {w : Plane → Fin n}
open Shift

def BestMarks (F : Set Region) (Ω : Region) (D : Set ℝ) (R : ℝ) (n : ℕ) : Prop :=
  LargeNets Ω R ∧ 0 < n ∧ (F ∩ markedFamily Ω D R n).Nonempty ∧
    ¬ (F ∩ markedFamily Ω D R (n+1)).Nonempty

theorem best_marks (hA : A ∈ F) (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hs : cols A - cols A ⊆ D) :
    ∃ R : ℝ, 0 < R ∧ ∃ n : ℕ, BestMarks F Ω D R n := by
  classical
  obtain ⟨r,hr,hL,hR⟩ := common_radius ha hm
  obtain ⟨N,hN⟩ := window_count ha r
  let P := fun k : ℕ => (F ∩ markedFamily Ω D r k).Nonempty
  have hb {k} (h : P k) : k ≤ N := by
    obtain ⟨B,_,hB,_,g,hg⟩ := h
    exact (hg.bound ha hB).trans (hN _ hB 0)
  have h₁ : P 1 := by
    refine ⟨A,hA,hc,hs,fun _ => 0,fun _ _ _ => rfl,?_⟩
    intro k p
    obtain ⟨a,h₁,h₂⟩ := hR A hc p
    exact ⟨a,h₁,Subsingleton.elim _ _,mem_closedBall.mpr (by rw [dist_comm]; exact h₂.le)⟩
  let n := Nat.findGreatest P N
  exact ⟨r,hr,n,hL,Nat.le_findGreatest (hb h₁) h₁,Nat.findGreatest_spec (hb h₁) h₁,
    fun h => Nat.not_succ_le_self n (Nat.le_findGreatest (hb h) h)⟩

theorem BestMarks.separate (H : BestMarks F Ω D R n) (hA : A ∈ F) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) (hd : cols A - cols A ⊆ D)
    (h : Marked Ω A R w) : Separate Ω A w := by
  intro a b he ha' hb'
  have hT := (column_cases ha hm hc (col_mem a)).resolve_left ha'
  have hU := (column_cases ha hm hc (col_mem b)).resolve_left hb'
  by_contra hn
  exact H.2.2.2 ⟨A,hA,hc,hd,_,h.separateMark ha hm hc H.1 he hT hU hn⟩

theorem best_flc (hF : AllMoves F) (hA : A ∈ F) (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hl : LocFinite D) (hs : cols A - cols A ⊆ D)
    (hN : BestMarks F Ω D R n) (hw : Marked Ω A R w)
    (ht : ColumnPeriod Ω t) (i : Fin n) :
    FLC (support (act (delta (0,t)) (lamp (tagSet A w i)))) := by
  letI : NeZero n := ⟨hN.2.1.ne'⟩
  apply LocalImages.flc
  let V := fun B (g : Plane → Fin n) => cols B - cols B ⊆ D ∧ Marked Ω B R g ∧ B ∈ F
  apply images_of_traces ha hc (V := V) (fun q => ⟨differences_recenter hs q,hw.recenter q,hF.move A hA q⟩)
  intro Y u C g hc' hV m f H h
  have hs' := fun j => (hV j).1
  have hf := h.marked H ha hc' hl hs' (fun j => (hV j).2.1)
  have hc'' := limit_cover ha hc' u
  have hsep := hN.separate (hF.closed u C fun i => (hV i).2.2) ha hm hc'' (limit_differences H hl hs') hf
  have hg := coherent_motion H ha hm hc' (clean_ultra u m) hl hs'
  intro r s hr hu
  exact matching_vertical ha hm hc'' ht (dvd_refl _) hf.1 hg hsep hr hu

theorem best_product (hF : AllMoves F) (hA : A ∈ F) (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hl : LocFinite D) (hs : cols A - cols A ⊆ D)
    (hN : BestMarks F Ω D R n) (hw : Marked Ω A R w) (i : Fin n) :
    ProductZero (lamp (tagSet A w i)) := by
  obtain ⟨t,ht⟩ := column_period ha hm
  have he := (hw.1.block i).solves hm hc
  rw [← tag_eq_part ha hm hw.1 i] at he
  have hp : ((0,t) : Plane) ≠ 0 := fun h => ht.1.ne' (congrArg Prod.snd h)
  refine product_after_delta ha ?_ (lamp_binary _).limited he hp ?_
    (best_flc hF hA ha hm hc hl hs hN hw ht i)
  · rw [lamp_support]
    exact (hc.locFinite ha).mono fun _ hx => hx.1
  apply zero_of_period _ (dvd_refl _)
  intro p
  simp only [strip,mem_setOf_eq,Prod.fst_add,add_zero]

theorem system_periodic (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hF : AllMoves F) (hA : A ∈ F) (hc : Covers Ω A) (hl : FLC (cols A)) :
    ∃ B ∈ F, Covers Ω B ∧ ∃ t : ℝ, 0 < t ∧ Repeats (cols B) t := by
  let D := cols A - cols A
  obtain ⟨R,_,n,hN⟩ := best_marks hA ha hm hc (D := D) Subset.rfl
  obtain ⟨C,hC⟩ := hN.2.2.1
  have hG := hF.meet (marked_closed (D := D) ha hl R hN.2.1)
  obtain ⟨B,hB,_⟩ := hG.minimal hC
  obtain ⟨hf,hc',hs,w,hw⟩ := hB.1
  have hl' : FLC (cols B) := LocFinite.mono hl hs
  have hp : ProductZero (lamp B) := by
    rw [← sum_tags B w]
    exact product_sum _ _ (fun i _ => best_product hF hf ha hm hc' hl hs hN hw i)
  exact ⟨B,hf,hc',LineMass.projection_period _ _ ha hm hc' (hB.recurrent hG)
    (initial_of_flc hl' hp) (Or.inl hl')⟩

end PlanarTiling.Project
