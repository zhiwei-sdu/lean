import PlanarTiling.ColumnMotion

/-! Stability is only asked for recentrings preserving the
whole projection. A general compactness theorem for the vague
topology is not required. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

def recenter (A : Region) (q : Plane) := (fun p => p-q) '' A

theorem cols_recenter (A : Region) (q : Plane) :
    cols (recenter A q) = (fun x => x-q.1) '' cols A := by
  rw [cols,recenter,image_image,cols,image_image]
  rfl

theorem recenter_cols_eq (h : Repeats (cols A) q.1) : cols (recenter A q) = cols A := by
  rw [cols_recenter]
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa only [sub_eq_add_neg] using (h.neg _).mp ha
  exact fun hx => ⟨x+q.1,(h x).mp hx,add_sub_cancel_right _ _⟩

def StableProjection (A : Region) : Prop :=
  ∀ (u : Ultrafilter (Finset Plane)) (q : Finset Plane → Plane),
    (∀ n, cols (recenter A (q n)) = cols A) →
    cols (Sites.limit (u : Filter (Finset Plane)) (fun n => recenter A (q n))) = cols A

variable {X : Type*} {u : Ultrafilter X} {C : X → Region} {v w : X → Plane}

theorem fixed_pair (ha : Admissible Ω) (hm : MeasurableSet Ω) (hl : LocFinite S)
    (hc : ∀ᶠ n in (u : Filter X), Covers Ω (C n))
    (hs : ∀ᶠ n in (u : Filter X), cols (C n) ⊆ S)
    (he : cols (Sites.limit (u : Filter X) C) = S)
    (hT : T ∈ Large Ω S)
    (hv : ∀ n, v n ∈ part (C n) T) (hw : ∀ n, w n ∈ part (C n) T)
    (hp : Tendsto v (u : Filter X) (𝓝 p)) (hq : Tendsto w (u : Filter X) (𝓝 q)) :
    ∀ᶠ n in (u : Filter X), v n - w n = p-q := by
  let A := Sites.limit (u : Filter X) C
  let a : ↥A := ⟨p,v,Eventually.of_forall fun n => (hv n).1,hp⟩
  let b : ↥A := ⟨q,w,Eventually.of_forall fun n => (hw n).1,hq⟩
  obtain ⟨m,H⟩ := limit_tracks ha hc
  have hva := H.unique ha hc a (Eventually.of_forall fun n => (hv n).1) hp
  have hwb := H.unique ha hc b (Eventually.of_forall fun n => (hw n).1) hq
  have h₁ : a.val.1 ∈ T := by
    obtain ⟨n,hn,hn'⟩ := (hva.and (on_fixed_column H hl hs a)).exists
    rw [← hn',hn]
    exact (hv n).2
  have h₂ : b.val.1 ∈ T := by
    obtain ⟨n,hn,hn'⟩ := (hwb.and (on_fixed_column H hl hs b)).exists
    rw [← hn',hn]
    exact (hw n).2
  have h₃ : b.val.1 ∈ component Ω (cols A) a.val.1 := by
    rw [show cols A = S from he,large_member hT h₁]
    exact h₂
  filter_upwards [hva,hwb,common_motion ha hm H hc (clean_ultra u m) hl hs h₃] with n hn hn' ht
  change p-m n a = q-m n b at ht
  rw [hn,hn',sub_eq_sub_iff_add_eq_add] at ht
  rw [sub_eq_sub_iff_add_eq_add]
  exact (add_comm _ _).trans ht.symm

end PlanarTiling.Project
