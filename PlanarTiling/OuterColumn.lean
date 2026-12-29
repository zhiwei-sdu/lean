import PlanarTiling.CutPeriod

/-! When a horizontal label sends 1 to 1, one of the two outer
vertical edges is isolated. The inequalities include a cut of label zero. -/
noncomputable section
namespace PlanarTiling.Shift
open Corner Masks Cycle
variable {ρ : ℝ →ₗ[ℚ] ℝ} {f : Flat →+ ℝ}

def marker (x y : ℝ) := atom 0 0 (x,y)

def columnOp (x : ℝ) (b : Bool) (n : ℕ) : GR Flat :=
  (marker x (bottom b n false) - marker x (topY b n false)) +
  (marker x (bottom b n true) - marker x (topY b n true))

def boundary (l : Lane) : GR Flat :=
  columnOp (west l) l.1 l.2 - columnOp (east l) l.1 l.2

theorem sum_boundary : signedCorners 0 0 = ∑ l, boundary l := by
  rw [signedCorners,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool]
  simp only [boundary,columnOp,marker,four,xl,yl,xr,yr,west,east]
  abel

theorem column_phase (hf : ∀ x y : ℝ, f (proj 0 0 (x,y)) = ρ x)
    (x : ℝ) (b : Bool) (n : ℕ) (z : ℝ) :
    phase f z (columnOp x b n) = if ρ x = z then columnOp x b n else 0 := by
  by_cases h : ρ x = z <;>
    simp only [columnOp,marker,map_add,map_sub,phase_atom,hf,h,if_true,if_false,
      sub_self,add_zero]

theorem endpoint_labels (h1 : ρ 1 = 1) (l : Lane) :
    ρ (west l) = (l.2.val:ℝ)+(if l.1 then ρ alpha else 0) ∧
    ρ (east l) = (l.2.val:ℝ)+(if l.1 then 1 else ρ alpha) := by
  have e (n : ℕ) : ρ (n:ℝ) = n := by
    simpa only [nsmul_eq_mul,mul_one,h1] using map_nsmul ρ n (1:ℝ)
  obtain ⟨b,n⟩ := l
  cases b <;> simp [west,east,leftX,rightX,e,h1]

def startLane : Lane :=
  ⟨false,⟨0,List.mem_toFinset.mpr ((mem₀ 0).mpr (by unfold In₀; decide))⟩⟩

def endLane : Lane := ⟨true,⟨N,List.mem_toFinset.mpr last_column.1⟩⟩

theorem start_label (h1 : ρ 1 = 1) (hα : 0 < ρ alpha) (l : Lane) :
    (ρ (west l) = 0 ↔ l = startLane) ∧ ρ (east l) ≠ 0 := by
  obtain ⟨hw,he⟩ := endpoint_labels h1 l
  rw [hw,he]
  obtain ⟨b,n⟩ := l
  have hn : 0 ≤ (n.val:ℝ) := Nat.cast_nonneg n.val
  cases b
  · simp only [Bool.false_eq_true,if_false,add_zero,Nat.cast_eq_zero]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,by linarith⟩
    · exact congrArg (Sigma.mk false) (Subtype.ext h)
    · exact congrArg (fun l : Lane => l.2.val) h
  · simp only [if_true]
    exact ⟨iff_of_false (by linarith) (by intro h; cases h),by linarith⟩

theorem end_label (h1 : ρ 1 = 1) (hα : ρ alpha ≤ 0) (l : Lane) :
    ρ (west l) ≠ (N:ℝ)+1 ∧ (ρ (east l) = (N:ℝ)+1 ↔ l = endLane) := by
  obtain ⟨hw,he⟩ := endpoint_labels h1 l
  rw [hw,he]
  obtain ⟨b,n⟩ := l
  have hn : (n.val:ℝ) ≤ N := by exact_mod_cast Col.le n
  cases b
  · simp only [Bool.false_eq_true,if_false]
    exact ⟨by linarith,iff_of_false (by linarith) (by intro h; cases h)⟩
  · simp only [if_true,add_left_inj,Nat.cast_inj]
    refine ⟨by linarith,⟨fun h => ?_,fun h => ?_⟩⟩
    · exact congrArg (Sigma.mk true) (Subtype.ext h)
    · exact congrArg (fun l : Lane => l.2.val) h

end PlanarTiling.Shift
