import PlanarTiling.CompactVertical

/-! # Two successive labels on the quotient by the period lattice

The horizontal label isolates the irrational cut. The oblique label
records a base index and a real multiple of the abscissa.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set
open Corner (Tor proj atom phase phase_atom GR nat_zero part descend)

def betaCut := alpha / (4 * (k:ℝ) * D)

theorem scale_cut : betaCut * (4 * k : ℝ) = alpha / D := by
  norm_num [betaCut,D,k]
  ring

theorem beta_ne_zero_label {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ alpha ≠ 0) : ρ betaCut ≠ 0 := by
  intro hb
  have e : (4*k*D) • betaCut = alpha := by
    rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,betaCut,
      mul_div_cancel₀ _ (by norm_num [D,k])]
  apply h
  rw [← e,map_nsmul,hb,smul_zero]

theorem height_label {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ 1 = 0)
    {t : ℝ} {c : ℤ} (he : (c:ℝ) = D*t) : ρ t = 0 := by
  have e : c • (1:ℝ) = D • t := by simpa [zsmul_eq_mul,nsmul_eq_mul] using he
  have h' := congrArg ρ e
  rw [map_zsmul,map_nsmul,h,smul_zero,nsmul_eq_mul] at h'
  exact (mul_eq_zero.mp h'.symm).resolve_left (by rw [parameters.2.2]; norm_num)

theorem edge_axis_label {d s t : ℝ} (hd : d ≠ 0) {ρ : ℝ →ₗ[ℚ] ℝ}
    (hα : ρ alpha ≠ 0) (h₁ : ρ 1 = 0) {c : ℤ} (hc : (c:ℝ) = D*t) :
    ∃ (f : Tor (d,s) (0,t) →+ ℝ) (r : ℝ),
      ∀ (x : ℝ) (n : ℕ) (q : ℤ),
        f (proj (d,s) (0,t) (x,(q:ℝ)/D + betaCut*n)) = r*x + n := by
  have hb := beta_ne_zero_label hα
  have ht := height_label h₁ hc
  let p : Plane →+ ℝ :=
    { toFun := fun a => (ρ a.2 - ρ s * a.1 / d)/ρ betaCut
      map_zero' := by simp
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,map_add]
        ring }
  have hu : p (d,s) = 0 := by simp [p,hd]
  have hv : p (0,t) = 0 := by simp [p,ht]
  obtain ⟨f,hf⟩ := descend p hu hv
  refine ⟨f,-(ρ s / d / ρ betaCut),?_⟩
  intro x n q
  have hq : ρ ((q:ℝ)/D) = 0 := height_label h₁ (c := q)
    (by rw [mul_div_cancel₀ _ (by rw [parameters.2.2]; norm_num)])
  have hn : ρ (betaCut*n) = n * ρ betaCut := by
    rw [mul_comm,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  rw [hf]
  change (ρ ((q:ℝ)/D + betaCut*n) - ρ s * x / d)/ρ betaCut = _
  rw [map_add,hq,hn]
  field_simp
  ring

variable {d s t : ℝ}
local notation "U" => ((d,s) : Plane)
local notation "V" => ((0,t) : Plane)

def cutAtom (u v : Plane) (n : ℕ) (y : ℝ) := atom u v ((n:ℝ)+alpha,y)

def pair (u v : Plane) (b : Bool) (n : ℕ) (j : Bool) :=
  let a := cutAtom u v n (bottom b n j)
  let z := cutAtom u v n (topY b n j)
  if b then a-z else z-a

theorem cut_col {ρ : ℝ →ₗ[ℚ] ℝ} (h₁ : ρ 1 = 0) (hα : ρ alpha ≠ 0)
    {f : Tor U V →+ ℝ} (hf : ∀ x y : ℝ, f (proj U V (x,y)) = ρ x)
    (b : Bool) (n : Col b) (j : Bool) :
    phase f (ρ alpha) (four U V (⟨b,n⟩,j)) = pair U V b n j := by
  have hn : ρ n.val = 0 := nat_zero h₁ _
  cases b <;>
    simp only [four,xl,xr,yl,yr,leftX,rightX,pair,cutAtom,map_sub,map_add,
      phase_atom,hf,hn,h₁,zero_add,if_neg (Ne.symm hα),if_true,if_false,
      Bool.false_eq_true,add_zero] <;> abel

def cutSum (u v : Plane) (l : Lane) :=
  pair u v l.1 l.2 false + pair u v l.1 l.2 true

theorem cut_restriction {ρ : ℝ →ₗ[ℚ] ℝ} (h₁ : ρ 1 = 0) (hα : ρ alpha ≠ 0)
    {f : Tor U V →+ ℝ} (hf : ∀ x y : ℝ, f (proj U V (x,y)) = ρ x) :
    part f (signedCorners U V) (ρ alpha) = ∑ l : Lane, cutSum U V l := by
  change phase f (ρ alpha) (signedCorners U V) = _
  rw [signedCorners,map_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  rintro ⟨b,n⟩ _
  rw [Fintype.sum_bool,add_comm,cut_col h₁ hα hf,cut_col h₁ hα hf]
  rfl

end PlanarTiling.CompactMasks
