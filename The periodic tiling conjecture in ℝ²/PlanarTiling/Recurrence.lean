import PlanarTiling.Patches
import PlanarTiling.Delone

/-! Relative density forces every nonzero transverse projection to
be infinite. Missing translates of a bounded window yield a zero limit. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter Metric
open scoped Pointwise

def DenseSites (S : Region) : Prop := ∃ R : ℝ, 0 < R ∧ ∀ x, ∃ y ∈ S, dist x y < R

variable {f g : Config} {S Ω Λ : Region}

theorem dense_of_tiling (ha : Admissible Ω) (hc : Covers Ω Λ) : DenseSites Λ := by
  obtain ⟨R,hR,h⟩ := relative_dense ha
  exact ⟨R,hR,h Λ hc⟩

theorem DenseSites.nonempty (h : DenseSites S) : S.Nonempty := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨y,hy,_⟩ := h 0
  exact ⟨y,hy⟩

theorem det_surj (u : Plane) (hu : u ≠ 0) : Surjective (det u) := by
  intro r
  by_cases h : u.1 = 0
  · have hn : u.2 ≠ 0 := fun h' => hu (Prod.ext h h')
    exact ⟨(-r/u.2,0),by simp [det,mul_div_cancel₀ _ hn]⟩
  · exact ⟨(0,r/u.1),by simp [det,mul_div_cancel₀ _ h]⟩

theorem DenseSites.wide (h : DenseSites S) : Wide S := by
  obtain ⟨R,_,h⟩ := h
  intro u hu hf
  obtain ⟨A,hA⟩ := hf.bddAbove
  have hd : Continuous (det u) :=
    (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).bddAbove_image hd.continuousOn
  obtain ⟨x,hx⟩ := det_surj u hu (A+B+1)
  obtain ⟨y,hy,hr⟩ := h x
  have h1 : det u y ≤ A := hA (mem_image_of_mem _ hy)
  have hm : x-y ∈ closedBall (0:Plane) R := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hr.le
  have h2 : det u (x-y) ≤ B := hB (mem_image_of_mem _ hm)
  have e : det u (x-y) = det u x - det u y := by
    simp only [det,Prod.fst_sub,Prod.snd_sub]
    ring
  linarith

theorem empty_windows (h : ¬DenseSites (support f)) :
    ∀ R : ℝ, 0 < R → ∃ a, ∀ x, dist x a < R → f x = 0 := by
  intro R hR
  by_contra! hn
  exact h ⟨R,hR,fun x => by
    obtain ⟨y,hr,hy⟩ := hn x
    exact ⟨y,hy,by rwa [dist_comm]⟩⟩

theorem copy_zero (h : ¬DenseSites (support f)) : LocalCopy 0 f := by
  intro W hw
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball (0:Plane)).mp hw
  obtain ⟨a,ha⟩ := empty_windows h (|r|+1) (by positivity)
  refine ⟨a,fun x hx => (ha (x+a) ?_).symm⟩
  rw [dist_eq_norm,add_sub_cancel_right,← dist_zero_right]
  exact (show dist x 0 < r from hr hx).trans (by linarith [le_abs_self r])

theorem LocalCopy.of_zero (h : LocalCopy f 0) : f = 0 := by
  funext x
  obtain ⟨_,he⟩ := h _ (finite_singleton x).isBounded
  exact he _ rfl

theorem MinimalHull.dense (h : MinimalHull f) (hn : f ≠ 0) : DenseSites (support f) := by
  by_contra he
  exact hn (h _ (copy_zero he)).of_zero

end PlanarTiling.Shift
