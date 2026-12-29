import PlanarTiling.ProjectMotion

/-! The colour-partition form of Lemma 7.1. Every fixed pair aligns
exactly, and consequently one threshold works for a finite test set. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

variable {X : Type*} {l : Filter X} {h : X → K → Plane}

theorem Mobile.align [Countable K] (H : Mobile F h l) (hd : d ≠ 0)
    (hs : ∀ p, Straight p d F) (i j : K) :
    ∀ᶠ n in l, det d (h n i - h n j) = 0 := by
  classical
  obtain ⟨G,hG,hB,hE⟩ := profiles hd H.meas H.bit hs
  obtain ⟨r,_,hi⟩ := H.active_profile hd hE i
  obtain ⟨t,_,hj⟩ := H.active_profile hd hE j
  obtain ⟨R,hR,hwin⟩ := image_window d (max r t)
  obtain ⟨s,hsub,_,hm⟩ := H.windows 0 R hR {i,j}
  let a : ↥s := ⟨i,hsub (by simp)⟩
  let b : ↥s := ⟨j,hsub (by simp)⟩
  let f := fun k : ↥s => G k.val
  let v := fun n (k : ↥s) => det d (h n k.val)
  have hv (k) : Tendsto (fun n => v n k) l (𝓝 0) := by
    have he := ((continuous_det d).tendsto 0).comp (H.small k.val)
    simpa only [v,comp_def,show det d 0 = 0 by simp [det]] using he
  have ha : Active f (ball 0 (max r t)) a := restrict_active (le_max_left _ _) hi
  have hb : Active f (ball 0 (max r t)) b := restrict_active (le_max_right _ _) hj
  have he : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball (0:ℝ) (max r t) →
      ∑ k, f k (x+v n k) = 1 := by
    filter_upwards [hm] with n hn
    exact project_motion (v := h n) (s := s) hd hE hwin hn
  have ht := exact_alignment (I := ↥s) (F := f) (h := v) (B := 1)
    (W := ball 0 (max r t)) (i := a) (j := b) isOpen_ball (by rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo)
    (fun k => hG k.val) (fun k => hB k.val) hv (fun _ => 1)
    he ha hb
  filter_upwards [ht] with n hn
  rw [det_sub,sub_eq_zero]
  exact hn

theorem mobile_line [Countable K] [l.NeBot] (H : Mobile F h l) :
    ∃ d ≠ 0, (∀ z, det d z = 0 → ∀ᵐ x ∂volume, ∀ k, F k x = F k (x+z)) ∧
      ∀ i j, ∀ᶠ n in l, det d (h n i - h n j) = 0 := by
  obtain ⟨u,hu,hs⟩ := H.directed.global H.meas
  exact ⟨u,hu,fun _ hz => slide_all hs hz,H.align hu hs⟩

theorem finite_align (hd : ∀ i j, ∀ᶠ n in l, det d (h n i - h n j) = 0) (s : Finset K) :
    ∀ᶠ n in l, ∀ i ∈ s, ∀ j ∈ s, det d (h n i - h n j) = 0 := by
  have he : ∀ᶠ n in l, ∀ i j : ↥s, det d (h n i.val - h n j.val) = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hd i j
  exact he.mono fun _ hn i hi j hj => hn ⟨i,hi⟩ ⟨j,hj⟩

end PlanarTiling.Ray
