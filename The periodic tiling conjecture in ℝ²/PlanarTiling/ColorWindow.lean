import PlanarTiling.ColorCoverage

/-! Matching on a larger window supplies all shifted exact-cover
identities. The cut-off depends on the finitely many tracks and
any finitely many additional colours that will be tested. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Ray Shift

theorem Tracks.color_window [l.NeBot] (H : Tracks l A B m) (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n))
    (p : Plane) (R : ℝ) (b : Finset (Colors l m)) :
    ∃ t : Finset (Colors l m), b ⊆ t ∧
      (∀ᵐ x ∂volume, x ∈ ball p R → ∀ k, k ∉ t → paint Ω (color l m) k x = 0) ∧
      (∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball p R →
        ∑ k ∈ t, paint Ω (color l m) k (x+step l m n k) = 1) := by
  classical
  obtain ⟨s,hs,he⟩ := H.window ha hc (ball p (R+1)) isBounded_ball
  let t := b ∪ s.image (color l m)
  have ht (a : ↥A) (has : a ∈ s) : color l m a ∈ t :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ has)
  have hb : ball p R ⊆ ball p (R+1) := ball_subset_ball (by linarith)
  refine ⟨t,Finset.subset_union_left,Eventually.of_forall ?_,?_⟩
  · intro x hx k hk
    apply lamp_off
    rintro ⟨a,rfl,ha'⟩
    exact hk (ht a (hs x (hb hx) a ha'))
  have hn : ∀ᶠ n in l, ∀ k : ↥t, ‖step l m n k.val‖ < 1 := by
    refine eventually_all.mpr fun k => ?_
    simpa only [mem_ball,dist_zero_right] using
      (step_small H k.val).eventually (ball_mem_nhds _ one_pos)
  filter_upwards [he,hn,eventually_all.mpr (fun a : ↥s => step_color l m a.val)]
    with n he' hn' hn''
  have eq (a : ↥s) (x : Plane) :
      x + step l m n (color l m a.val) - a.val.val = x - m n a.val := by
    rw [hn'' a,error]
    abel
  filter_upwards [he'] with x hx hx'
  obtain ⟨a,ha',hu⟩ := hx (hb hx')
  have hit : x + step l m n (color l m a.val) ∈ lit Ω (color l m) (color l m a.val) :=
    ⟨a.val,rfl,by rwa [eq a]⟩
  rw [Finset.sum_eq_single_of_mem (color l m a.val) (ht _ a.property)]
  · exact lamp_on hit
  intro k hk hne
  apply lamp_off
  rintro ⟨c,hc',hc''⟩
  have hw : x+step l m n k ∈ ball p (R+1) := by
    rw [mem_ball] at hx' ⊢
    linarith [walk_dist x p (step l m n k),hn' ⟨k,hk⟩]
  let d : ↥s := ⟨c,hs _ hw c hc''⟩
  have hd : x - m n d.val ∈ Ω := by
    rw [← eq d]
    change x + step l m n (color l m c) - c.val ∈ Ω
    rwa [hc']
  exact hne (hc'.symm.trans (congrArg (fun j : ↥s => color l m j.val) (hu d hd)))

end PlanarTiling.Sites
