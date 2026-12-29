import PlanarTiling.CompactCorners

/-! # A graph label and the lowest horizontal face

The second moment kills the label of 1. A test at the smaller of
0 and the label of α then detects the lowest face of a type-0 column.
The exceptional cut at N leaves every type-1 column strictly above it.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set
open Corner (graph graph_at nat_zero vertical_lattice_of_labels)

private theorem sum_fourways (I : Bool → Type) [∀ b, Fintype (I b)]
    {A : Type*} [AddCommMonoid A] (f : ((Σ t, I t) × Bool) → A) :
    ∑ i, f i =
    (∑ j : I false, (f (⟨false,j⟩,false) + f (⟨false,j⟩,true))) +
    (∑ j : I true, (f (⟨true,j⟩,false) + f (⟨true,j⟩,true))) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,Fintype.sum_bool,add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> rw [Fintype.sum_bool,add_comm]

theorem byColumn {A : Type*} [AddCommMonoid A] (f : RectIndex → A) :
    ∑ i, f i =
    (∑ j : Col false, (f (⟨false,j⟩,false) + f (⟨false,j⟩,true))) +
    (∑ j : Col true, (f (⟨true,j⟩,false) + f (⟨true,j⟩,true))) :=
  sum_fourways Col f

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
    210 * (2 * (ρ (xr0 t) - ρ (xl0 t)) * (1/(D:ℝ))) := by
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
  rw [parameters.2.2] at hz
  norm_num at hz
  linarith only [hz]

theorem shift_nonneg (n : ℕ) : 0 ≤ shift n := by
  have a := alpha_range.1
  unfold shift
  positivity

theorem zero_faces : lo false k = 0 ∧ k ∈ S₀ := by
  constructor
  · have h : cellIndex false k = 0 := by decide
    have e : baseIndex k = 0 := by decide
    simp [lo,h,shift,e,show k ≠ N by decide]
  exact (mem₀ _).mpr ⟨0,by unfold Base₀; decide,1,Or.inr rfl,by simp [column]⟩

theorem above_zero (n : Col true) : 0 < lo true n := by
  have hD := positive_D
  have ha := alpha_range.1
  rw [lo]
  split
  · exact div_pos ha hD
  rename_i hn
  by_cases h : baseIndex n = 0
  · obtain ⟨b,hb,d,hd,e⟩ := (mem₁ _).mp (List.mem_toFinset.mp n.property)
    have eq : b = 0 := by rwa [← e,recover_base hb.1 hb.2.1 (by omega)] at h
    have h0 : n.val = 0 := by
      rcases hd with rfl|rfl <;> subst b
      · simpa [column] using e.symm
      exact (hn e.symm).elim
    rw [h0]
    exact add_pos_of_pos_of_nonneg
      (div_pos (by exact_mod_cast (show 0 < cellIndex true 0 by decide)) hD) (shift_nonneg 0)
  have hp : 0 < (baseIndex n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hk : 0 < (k:ℝ) := by norm_num [k]
  exact add_pos_of_nonneg_of_pos (by positivity) (by unfold shift; positivity)

end PlanarTiling.CompactMasks
