import PlanarTiling.TwoLabels

/-! The middle fiber yields a period on a finite-coset carrier.
All translations are evaluated on the entire original center set. -/
noncomputable section
namespace PlanarTiling.Shift
open Corner Mixed Function Masks
variable {u v : Plane} {Λ : Region} {f g : Flat →+ ℝ} {r : ℝ}

theorem flat_cut_eval (Λ : Region) (x : Plane) (e : Edge) :
    act (cutPair 0 0 e) (reflected Λ) (proj 0 0 (-(x+(alpha,0)))) =
      if e.1 then jump Λ x e else -jump Λ x e := by
  have hw (n : ℕ) (y : ℝ) : x+(alpha,0)-cutPoint n y = x-((n:ℝ),y) := by
    ext <;> simp [cutPoint]
  obtain ⟨b,n,j⟩ := e
  cases b <;> simp only [cutPair,Bool.false_eq_true,if_true,if_false,
    act_sub,reflected_atom,hw]
  · rw [← neg_sub]
    rfl
  · rfl

theorem flat_edges (hc : Covers starTile Λ) (h : CosetCover Λ u v)
    (h1 : f (proj 0 0 u) = 0) (h2 : f (proj 0 0 v) = 0)
    (h3 : g (proj 0 0 u) = 0) (h4 : g (proj 0 0 v) = 0)
    {ρ : ℝ →ₗ[ℚ] ℝ} (hf : ∀ x y : ℝ, f (proj 0 0 (x,y)) = ρ x)
    (hr : ρ 1 = 0) (ha : ρ alpha = 1) (hg : HeightRule g r) : EdgeData Λ := by
  have hcut := restrict_reflected h h1 h2 (reflected_corners hc) (ρ alpha)
  change act (part f (signedCorners 0 0) (ρ alpha)) (reflected Λ) = 0 at hcut
  have eq : part f (signedCorners 0 0) (ρ alpha) =
      ∑ i : RectIndex, cutPair 0 0 (rectEdge i) :=
    cut_restriction (d := 0) (s := 0) (t := 0) (f := f) (ρ := ρ) hr (by rw [ha]; norm_num) hf
  rw [eq] at hcut
  refine ⟨r,Finset.univ.map rectEdge,edge_image,?_⟩
  intro z x
  let w := z + g (proj 0 0 (alpha,0))
  have he := congrFun (restrict_reflected h h3 h4 hcut w) (proj 0 0 (-(x+(alpha,0))))
  rw [map_sum,act_sum,Pi.zero_apply] at he
  rw [Finset.sum_map]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  have hp : phase g w (cutPair 0 0 (rectEdge i)) =
      if label r (rectEdge i) = z then cutPair 0 0 (rectEdge i) else 0 :=
    phase_cut (d := 0) (s := 0) (t := 0) (g := g) (r := r) hg z (rectEdge i)
  rw [hp]
  by_cases hh : label r (rectEdge i) = z
  · rw [if_pos hh,if_pos hh,flat_cut_eval]
  · rw [if_neg hh,if_neg hh,act_zero]

theorem period_from_edges (he : EdgeData Λ) : HasPeriod Λ := by
  obtain ⟨h,hp,hm,_⟩ := forbidden_period he
  exact ⟨_,by simp [hp.ne'],hm⟩

end PlanarTiling.Shift
