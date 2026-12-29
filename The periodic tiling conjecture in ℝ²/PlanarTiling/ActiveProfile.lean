import PlanarTiling.Profile
import PlanarTiling.ExactAlignment

/-! Every positive colour occurs in a bounded transverse window.
Restriction to larger finite alphabets preserves that activity. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

variable {X : Type*} {l : Filter X} {h : X → K → Plane} {G : K → ℝ → ℤ}

theorem Mobile.active_profile (H : Mobile F h l) (hd : d ≠ 0)
    (he : ∀ᵐ x ∂volume, ∀ k, F k x = G k (det d x)) (i : K) :
    ∃ r : ℝ, 0 < r ∧ Active G (ball 0 r) i := by
  by_contra hn
  have hb (n : ℕ) : ∀ᵐ t ∂volume, ¬(t ∈ ball (0:ℝ) (n+1) ∧
      G i t = 1 ∧ ∀ j, j ≠ i → G j t = 0) :=
    not_frequently.mp (fun hc => hn ⟨n+1,by positivity,hc⟩)
  obtain ⟨x,hx,hp,he',hh⟩ := ((H.active i).and_eventually (H.pure.and
    (he.and ((transverse_nulls hd 0).ae (ae_all_iff.mpr hb))))).exists
  rw [sub_zero] at hh
  obtain ⟨n,hn⟩ := exists_nat_gt ‖det d x‖
  apply hh n
  refine ⟨by rw [mem_ball,dist_zero_right]; linarith,(he' i).symm.trans hx,?_⟩
  intro j hj
  exact (he' j).symm.trans ((hp.at_one hx).2 _ hj)

theorem restrict_active {s : Finset K} {i : ↥s} {r t : ℝ}
    (hr : r ≤ t) (hi : Active G (ball 0 r) i.val) :
    Active (fun j : ↥s => G j.val) (ball 0 t) i := by
  refine hi.mono fun x hx => ⟨ball_subset_ball hr hx.1,hx.2.1,?_⟩
  exact fun j hj => hx.2.2 _ (fun he => hj (Subtype.ext he))

theorem image_window (d : Plane) (r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ ball (0:ℝ) r, ∀ y ∈ ball (0:ℝ) 1,
        sample 0 d t y ∈ ball 0 R := by
  have hk := ((isCompact_closedBall (0:ℝ) r).prod (isCompact_closedBall (0:ℝ) 1)).image
    (sample_cont 0 d)
  obtain ⟨R,hR,hb⟩ := hk.isBounded.subset_ball_lt 0 0
  exact ⟨R,hR,fun t ht y hy => hb ⟨(t,y),⟨ball_subset_closedBall ht,ball_subset_closedBall hy⟩,rfl⟩⟩

end PlanarTiling.Ray
