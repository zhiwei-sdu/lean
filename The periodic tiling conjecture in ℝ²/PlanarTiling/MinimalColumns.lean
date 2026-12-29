import PlanarTiling.StableProjection

/-! Minimal actual projections by Zorn's lemma. Column containment
is closed when the ambient projection is locally finite. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}


theorem cols_limit_subset {X : Type*} {l : Filter X} [l.NeBot] {C : X → Region}
    (hl : LocFinite S) (hc : ∀ᶠ n in l, cols (C n) ⊆ S) :
    cols (Sites.limit l C) ⊆ S := by
  rintro _ ⟨p,⟨f,hf,hp⟩,rfl⟩
  have hx : ∀ᶠ n in l, (f n).1 ∈ S := by
    filter_upwards [hc,hf] with n hn h
    exact hn ⟨_,h,rfl⟩
  obtain ⟨n,hn,he⟩ := (hx.and (eventually_fixed hl
    ((continuous_fst.tendsto p).comp hp) hx)).exists
  exact he ▸ hn

structure ClosedFamily (F : Set Region) : Prop where
  finite : ∀ A ∈ F, LocFinite (cols A)
  closed : ∀ {X : Type} (u : Ultrafilter X) (C : X → Region), (∀ n, C n ∈ F) →
    Sites.limit (u : Filter X) C ∈ F
  shift : ∀ A ∈ F, ∀ q, cols (recenter A q) = cols A → recenter A q ∈ F

def MinCols (F : Set Region) (A : Region) : Prop :=
  A ∈ F ∧ ∀ B ∈ F, cols B ⊆ cols A → cols B = cols A

variable {F : Set Region}

theorem ClosedFamily.lower_bound (h : ClosedFamily F) {C : Set (Set ℝ)}
    (hs : C ⊆ cols '' F) (hc : IsChain (· ⊆ ·) C) (hne : C.Nonempty) :
    ∃ L ∈ cols '' F, ∀ s ∈ C, L ⊆ s := by
  classical
  letI : Nonempty ↥C := hne.to_subtype
  letI : IsDirected ↥C (· ≥ ·) := ⟨by
    intro a b
    rcases hc.total a.property b.property with h|h
    · exact ⟨a,le_rfl,h⟩
    exact ⟨b,h,le_rfl⟩⟩
  let u : Ultrafilter ↥C := Ultrafilter.of atBot
  choose D hD he using fun i : ↥C => hs i.property
  refine ⟨_,⟨_,h.closed u D hD,rfl⟩,?_⟩
  intro s hs'
  let i : ↥C := ⟨s,hs'⟩
  have hl : LocFinite s := by
    change LocFinite i.val
    rw [← he i]
    exact h.finite (D i) (hD i)
  apply cols_limit_subset hl
  filter_upwards [(eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)] with n hn
  rw [he n]
  exact hn

theorem ClosedFamily.minimal (h : ClosedFamily F) (hA : A ∈ F) :
    ∃ B, MinCols F B ∧ cols B ⊆ cols A := by
  obtain ⟨m,hm,hmin⟩ := zorn_superset_nonempty (cols '' F)
    (fun _ hs hc hn => h.lower_bound hs hc hn) _ (mem_image_of_mem cols hA)
  obtain ⟨B,hB,rfl⟩ := hmin.1
  exact ⟨B,⟨hB,fun _ hx hs => hs.antisymm
    (hmin.le_of_le (mem_image_of_mem cols hx) hs)⟩,hm⟩

theorem MinCols.limit_eq (h : MinCols F A) (hf : ClosedFamily F)
    {X : Type} (u : Ultrafilter X) (q : X → Plane)
    (he : ∀ n, cols (recenter A (q n)) = cols A) :
    cols (Sites.limit (u : Filter X) (fun n => recenter A (q n))) = cols A :=
  h.2 _ (hf.closed u _ fun n => hf.shift A h.1 _ (he n))
    (cols_limit_subset (hf.finite _ h.1) (Eventually.of_forall fun n => (he n).subset))

theorem MinCols.stable (h : MinCols F A) (hf : ClosedFamily F) : StableProjection A :=
  fun u q he => h.limit_eq hf u q he

end PlanarTiling.Project
