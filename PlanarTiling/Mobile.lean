import PlanarTiling.GlobalRays

/-! Moving a countable partition by small class-dependent errors.
A finite test set may be enlarged to capture all colours in a
window, before and after motion. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

variable {X : Type*} {l : Filter X} {h : X → K → Plane}

structure Mobile (F : K → Config) (h : X → K → Plane) (l : Filter X) : Prop where
  meas : ∀ k, Measurable (F k)
  bit : ∀ k, Binary (F k)
  pure : ∀ᵐ x ∂volume, Pure (fun k => F k x)
  active : ∀ k, ∃ᵐ x ∂volume, F k x = 1
  small : ∀ k, Tendsto (fun n => h n k) l (𝓝 0)
  distinct : ∀ i j, i ≠ j → ∀ᶠ n in l, h n i ≠ h n j
  windows : ∀ (p : Plane) (R : ℝ), 0 < R → ∀ b : Finset K, ∃ s : Finset K, b ⊆ s ∧
    (∀ᵐ x ∂volume, x ∈ ball p R → ∀ i, i ∉ s → F i x = 0) ∧
    (∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball p R → ∑ k ∈ s, F k (x+h n k) = 1)

theorem Mobile.inject (H : Mobile F h l) (s : Finset K) :
    ∀ᶠ n in l, Injective (fun i : ↥s => h n i.val) := by
  have hu : ∀ᶠ n in l, ∀ i j : ↥s, h n i.val = h n j.val → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i.val = j.val
    · exact Eventually.of_forall fun _ _ => Subtype.ext hij
    exact (H.distinct i j hij).mono fun _ hn hne => (hn hne).elim
  exact hu.mono fun _ hn _ _ => hn _ _

theorem Mobile.directed [l.NeBot] (H : Mobile F h l) : Directed F := by
  classical
  intro p
  obtain ⟨s,_,ht,hs⟩ := H.windows p 1 one_pos ∅
  let f := fun i : ↥s => F i.val
  let g := fun n (i : ↥s) => h n i.val
  have hp : ∀ᵐ x ∂volume, x ∈ ball p 1 → Pure (fun i => f i x) := by
    filter_upwards [ht,H.pure] with x hx hy hx'
    obtain ⟨i,hi,he⟩ := hy
    have his : i ∈ s := by
      by_contra hn
      exact one_ne_zero (hi.symm.trans (hx hx' i hn))
    exact ⟨⟨i,his⟩,hi,fun _ hn => he _ (fun heq => hn (Subtype.ext heq))⟩
  have hw : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball p 1 → ∑ i, f i (x+g n i) = 1 := by
    filter_upwards [hs] with n hn
    filter_upwards [hn] with x hx hx'
    exact (Finset.sum_coe_sort s (fun i => F i (x+h n i))).trans (hx hx')
  obtain ⟨u,hu,r,hr,he⟩ := local_partition (F := f) (h := g) one_pos
    (fun i => H.meas _) (fun i => H.bit _) hp (fun i => H.small _) (H.inject s) hw
  refine ⟨u,hu,min r (1/2),lt_min hr (by norm_num),?_⟩
  intro z hz hz'
  filter_upwards [ht,(plane_translate (-z)).quasiMeasurePreserving.ae ht,
    he z hz (hz'.trans_le (min_le_left _ _))] with x hx hy hw' hx' i
  by_cases hi : i ∈ s
  · exact hw' (ball_subset_ball (min_le_left _ _) hx') ⟨i,hi⟩
  rw [sub_neg_eq_add] at hy
  have hk : x+z ∈ ball p 1 := by
    rw [mem_ball] at hx' ⊢
    linarith [walk_dist x p z,min_le_right r (1/2)]
  exact (hx (ball_subset_ball ((min_le_right _ _).trans (by norm_num)) hx') i hi).trans
    (hy hk i hi).symm

end PlanarTiling.Ray
