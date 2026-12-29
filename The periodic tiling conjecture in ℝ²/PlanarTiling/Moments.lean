import PlanarTiling.Columns
import PlanarTiling.Weights

/-! Second and third moments force a vertical period. The polynomial
in the third-moment step is centered at the common boundary of the two
height bands. This avoids a Fourier transform of a segment measure. -/
noncomputable section
namespace PlanarTiling.Corner
open Masks

def graph (ρ : ℝ →ₗ[ℚ] ℝ) : Plane →+ ℝ :=
  AddMonoidHom.mk' (fun p : Plane => ρ p.1 + p.2) (by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    ring)

theorem graph_at (ρ : ℝ →ₗ[ℚ] ℝ) (x y : ℝ) : graph ρ (x,y) = ρ x + y := rfl

def onCol (ρ : ℝ →ₗ[ℚ] ℝ) (P : ℝ → ℝ) (t : Bool) (n : Col t) (j : Bool) :=
  diff (fun x => P (graph ρ x)) (⟨t,n⟩,j)

theorem onCol_def (ρ : ℝ →ₗ[ℚ] ℝ) (P : ℝ → ℝ) (t : Bool) (n : Col t) (j : Bool) :
    onCol ρ P t n j =
      P (ρ n + ρ (xl0 t) + bottom t n j) - P (ρ n + ρ (xr0 t) + bottom t n j) -
      P (ρ n + ρ (xl0 t) + topY t n j) + P (ρ n + ρ (xr0 t) + topY t n j) := by
  simp only [onCol,diff,xl,xr,yl,yr,graph_at,leftX,rightX,xl0,xr0,map_add]

theorem second_col (ρ : ℝ →ₗ[ℚ] ℝ) (t : Bool) (n : Col t) :
    onCol ρ (fun z => z^2) t n false + onCol ρ (fun z => z^2) t n true =
      2 * (ρ (xr0 t) - ρ (xl0 t)) * (1/(D:ℝ)) := by
  rw [onCol_def,onCol_def,← heightSum t n]
  ring

theorem second_sum (ρ : ℝ →ₗ[ℚ] ℝ) (t : Bool) :
    ∑ n : Col t, (onCol ρ (fun z => z^2) t n false + onCol ρ (fun z => z^2) t n true) =
    22050 * (2 * (ρ (xr0 t) - ρ (xl0 t)) * (1/(D:ℝ))) := by
  simp only [second_col,Finset.sum_const,Finset.card_univ,cardCol,nsmul_eq_mul]
  norm_num

def TestZero (ρ : ℝ →ₗ[ℚ] ℝ) : Prop :=
  ∀ P : ℝ → ℝ, (∑ i : RectIndex, diff (fun x => P (graph ρ x)) i) = 0

theorem square_moment {ρ : ℝ →ₗ[ℚ] ℝ} (h : TestZero ρ) : ρ 1 = 0 := by
  have hz := h (fun z => z^2)
  rw [byColumn] at hz
  change (∑ n : Col false, (onCol ρ (fun z => z^2) false n false +
    onCol ρ (fun z => z^2) false n true)) +
    (∑ n : Col true, (onCol ρ (fun z => z^2) true n false +
    onCol ρ (fun z => z^2) true n true)) = 0 at hz
  have hz := (congrArg₂ (fun a b : ℝ => a+b) (second_sum ρ false) (second_sum ρ true)).symm.trans hz
  simp only [xr0,xl0,Bool.false_eq_true,if_true,if_false,map_zero] at hz
  rw [parameters.2.2.2] at hz
  norm_num at hz
  linarith only [hz]

def cubic (a z : ℝ) := -a * (2*z^3 - 3*(a+2)*z^2)

theorem nat_zero {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ 1 = 0) (n : ℕ) : ρ n = 0 := by
  simpa [h] using (map_nsmul ρ n (1:ℝ))

theorem third_col {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ 1 = 0) (t : Bool) (n : Col t) (j : Bool) :
    onCol ρ (cubic (ρ alpha)) t n j = 6 * (ρ alpha)^2 *
      (topY t n j - bottom t n j) *
      (if t then bottom t n j + topY t n j - 2 else 2 - bottom t n j - topY t n j) := by
  rw [onCol_def,nat_zero h]
  cases t <;> simp only [xl0,xr0,map_zero,h,Bool.false_eq_true,if_true,if_false,cubic] <;> ring

theorem third_sign {ρ : ℝ →ₗ[ℚ] ℝ} (h : ρ 1 = 0) (ha : ρ alpha ≠ 0)
    (t : Bool) (n : Col t) :
    0 < onCol ρ (cubic (ρ alpha)) t n false + onCol ρ (cubic (ρ alpha)) t n true := by
  have hs : 0 < 6 * (ρ alpha)^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero ha)
  have hf := first_strict t n (Col.le n)
  have a := column_heights t n (Col.le n) false
  have b := column_heights t n (Col.le n) true
  rw [third_col h,third_col h]
  apply add_pos_of_pos_of_nonneg
  · apply mul_pos (mul_pos hs (sub_pos.mpr hf))
    cases t <;> simp only [Bool.false_eq_true,if_true,if_false,height] at a ⊢ <;> linarith
  · apply mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr b.2.1))
    cases t <;> simp only [Bool.false_eq_true,if_true,if_false,height] at b ⊢ <;> linarith

theorem cubic_moment {ρ : ℝ →ₗ[ℚ] ℝ} (h : TestZero ρ) : ρ alpha = 0 := by
  by_contra ha
  let P := cubic (ρ alpha)
  have hp (t : Bool) :
      0 < ∑ n : Col t, (onCol ρ P t n false + onCol ρ P t n true) := by
    have hn : (Finset.univ : Finset (Col t)).Nonempty := by
      rw [← Finset.card_pos,Finset.card_univ,cardCol]
      decide
    exact Finset.sum_pos (fun n _ => third_sign (square_moment h) ha t n) hn
  have hz := h P
  rw [byColumn] at hz
  exact (add_pos (hp false) (hp true)).ne' hz

theorem graph_labels {Λ : Region} (hc : Covers starTile Λ) {u v : Plane}
    (hd : det u v ≠ 0) (hu : Period Λ u) (hv : Period Λ v)
    (ρ : ℝ →ₗ[ℚ] ℝ) (hu' : ρ u.1 + u.2 = 0) (hv' : ρ v.1 + v.2 = 0) :
    ρ 1 = 0 ∧ ρ alpha = 0 := by
  have h : TestZero ρ := test_corners hc hd hu hv (graph ρ) hu' hv'
  exact ⟨square_moment h,cubic_moment h⟩

end PlanarTiling.Corner
