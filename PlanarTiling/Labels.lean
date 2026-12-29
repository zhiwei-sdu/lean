import PlanarTiling.Graph

/-! Linear labels on the one-cut example. A single rational linear functional
on the line works both for the cut and for the sloped endpoints. -/
noncomputable section
namespace PlanarTiling.Corner
open Masks

theorem cut_function : ∃ ρ : ℝ →ₗ[ℚ] ℝ, ρ 1 = 0 ∧ ρ alpha = 1 := by
  let p := Submodule.span ℚ ({(1:ℝ)} : Set ℝ)
  have h : alpha ∉ p := by
    intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
    rw [Rat.smul_def,mul_one] at hq
    exact alpha_ne_rat q hq.symm
  obtain ⟨ρ,hρ,hα⟩ :=
    (0 : p →ₗ[ℚ] ℝ).exists_extend_of_notMem h 1
  exact ⟨ρ,LinearMap.congr_fun hρ ⟨1,Submodule.subset_span (Set.mem_singleton (1:ℝ))⟩,hα⟩

theorem kill_rat {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ 1 = 0) (q : ℚ) : ρ (q:ℝ) = 0 := by
  have ht := map_smul ρ q (1:ℝ)
  simpa only [Rat.smul_def,mul_one,h,mul_zero] using ht

theorem beta_ne_zero_label {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ alpha ≠ 0) : ρ beta ≠ 0 := by
  intro hb
  have e : (D*N) • beta = alpha := by
    rw [nsmul_eq_mul,Nat.cast_mul,beta,mul_div_cancel₀ _ (by rw [parameters.2.2.2,parameters.2.2.1]; norm_num)]
  apply h
  rw [← e,map_nsmul,hb,smul_zero]

theorem height_label {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ 1 = 0)
    {t : ℝ} {c : ℤ} (he : (c:ℝ) = D*t) : ρ t = 0 := by
  have e : c • (1:ℝ) = D • t := by simpa [zsmul_eq_mul,nsmul_eq_mul] using he
  have h' := congrArg ρ e
  rw [map_zsmul,map_nsmul,h,smul_zero,nsmul_eq_mul] at h'
  exact (mul_eq_zero.mp h'.symm).resolve_left (by rw [parameters.2.2.2]; norm_num)

theorem horizontal_axis_label {d s t : ℝ} {ρ : ℝ →ₗ[ℚ] ℝ}
    (hd : ρ d = 0) :
    ∃ f : Tor (d,s) (0,t) →+ ℝ, ∀ x y : ℝ, f (proj (d,s) (0,t) (x,y)) = ρ x := by
  let p : Plane →+ ℝ :=
    { toFun := fun a => ρ a.1
      map_zero' := map_zero ρ
      map_add' := fun a b => map_add ρ a.1 b.1 }
  obtain ⟨f,hf⟩ := descend (u := (d,s)) (v := (0,t)) p hd (map_zero ρ)
  exact ⟨f,fun x y => hf (x,y)⟩

theorem edge_axis_label {d s t : ℝ} (hd : d ≠ 0) {ρ : ℝ →ₗ[ℚ] ℝ}
    (hα : ρ alpha ≠ 0) (h₁ : ρ 1 = 0) {c : ℤ} (hc : (c:ℝ) = D*t) :
    ∃ (f : Tor (d,s) (0,t) →+ ℝ) (r : ℝ),
      ∀ (x : ℝ) (n : ℕ) (q : ℤ),
        f (proj (d,s) (0,t) (x,(q:ℝ)/D + beta*n)) = r*x + n := by
  have hb := beta_ne_zero_label hα
  have ht := height_label h₁ hc
  let p : Plane →+ ℝ :=
    { toFun := fun a => (ρ a.2 - ρ s * a.1 / d)/ρ beta
      map_zero' := by simp
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,map_add]
        ring }
  have hu : p (d,s) = 0 := by simp [p,hd]
  have hv : p (0,t) = 0 := by simp [p,ht]
  obtain ⟨f,hf⟩ := descend p hu hv
  refine ⟨f,-(ρ s / d / ρ beta),?_⟩
  intro x n q
  have hq : ρ ((q:ℝ)/D) = 0 := height_label h₁ (c := q)
    (by rw [mul_div_cancel₀ _ (by rw [parameters.2.2.2]; norm_num)])
  have hn : ρ (beta*n) = n * ρ beta := by
    rw [mul_comm,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  rw [hf]
  change (ρ ((q:ℝ)/D + beta*n) - ρ s * x / d)/ρ beta = _
  rw [map_add,hq,hn]
  field_simp
  ring

end PlanarTiling.Corner
