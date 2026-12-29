import PlanarTiling.OuterColumn

/-! Isolating just one pair of points in the exceptional outer columns.
Their separation is a genuine period, even with no a priori periodicity
of the center set. -/
noncomputable section
namespace PlanarTiling.Shift
open Corner Masks Cycle Function Mixed
variable {ρ : ℝ →ₗ[ℚ] ℝ} {f g : Flat →+ ℝ} {Λ : Region} {r : ℝ}

theorem start_phase (hf : ∀ x y : ℝ, f (proj 0 0 (x,y)) = ρ x)
    (h1 : ρ 1 = 1) (hα : 0 < ρ alpha) :
    phase f 0 (signedCorners 0 0) = columnOp 0 false 0 := by
  rw [sum_boundary,map_sum,Finset.sum_eq_single_of_mem startLane (Finset.mem_univ _)]
  · obtain ⟨a,b⟩ := start_label h1 hα startLane
    rw [boundary,map_sub,column_phase hf,column_phase hf,if_pos (a.mpr rfl),
      if_neg b,sub_zero]
    change columnOp (((0:ℕ):ℝ)+0) false 0 = _
    rw [Nat.cast_zero,add_zero]
  · intro l _ hn
    obtain ⟨a,b⟩ := start_label h1 hα l
    rw [boundary,map_sub,column_phase hf,column_phase hf,if_neg (mt a.mp hn),if_neg b,sub_zero]

theorem end_phase (hf : ∀ x y : ℝ, f (proj 0 0 (x,y)) = ρ x)
    (h1 : ρ 1 = 1) (hα : ρ alpha ≤ 0) :
    phase f ((N:ℝ)+1) (signedCorners 0 0) = 0 - columnOp ((N:ℝ)+1) true N := by
  rw [sum_boundary,map_sum,Finset.sum_eq_single_of_mem endLane (Finset.mem_univ _)]
  · obtain ⟨a,b⟩ := end_label h1 hα endLane
    rw [boundary,map_sub,column_phase hf,column_phase hf,if_neg a,if_pos (b.mpr rfl)]
    rfl
  · intro l _ hn
    obtain ⟨a,b⟩ := end_label h1 hα l
    rw [boundary,map_sub,column_phase hf,column_phase hf,if_neg a,if_neg (mt b.mp hn),sub_zero]

theorem period_markers {x y z : ℝ} (hne : y ≠ z)
    (he : act (marker x y - marker x z) (reflected Λ) = 0) : HasPeriod Λ := by
  refine ⟨((x,y):Plane)-(x,z),sub_ne_zero.mpr (fun h => hne (congrArg Prod.snd h)),?_⟩
  intro a
  have h := congrFun he (proj 0 0 (-(a+(x,y))))
  rw [act_sub,marker,marker,reflected_atom,reflected_atom,Pi.zero_apply,sub_eq_zero,
    add_sub_cancel_right,add_sub_assoc] at h
  constructor
  · intro h1
    by_contra h2
    rw [bit_yes h1,bit_no h2] at h
    contradiction
  · intro h2
    by_contra h1
    rw [bit_yes h2,bit_no h1] at h
    contradiction

theorem period_start (he : act (columnOp 0 false 0) (reflected Λ) = 0) : HasPeriod Λ := by
  have e : columnOp 0 false 0 = marker 0 0 - marker 0 (1/(D:ℝ)) := by
    simp [columnOp,bottom,topY,height,cell,parityDigit,smallDigit]
  rw [e] at he
  exact period_markers (one_div_pos.mpr D_pos).ne he

theorem end_pair (hg : HeightRule g r) (x : ℝ) :
    phase g (r*x) (columnOp x true N) =
      marker x (bottom true N true) - marker x (topY true N false) := by
  have hh (q n : ℕ) : g (proj 0 0 (x,height true + (q:ℝ)/D + beta*n)) = r*x+n := by
    have he := hg x n ((D:ℤ)+q)
    push_cast at he
    rw [add_div,div_self D_pos.ne',add_assoc] at he
    rw [add_assoc]
    exact he
  have hz (q : ℕ) : g (proj 0 0 (x,height true + (q:ℝ)/D)) = r*x := by simpa using hh q 0
  have e : r*x+(N:ℝ) ≠ r*x := by
    have hn : (0:ℝ) < N := by rw [parameters.2.2.1]; norm_num
    linarith
  have hq : g (proj 0 0 (x,height true + ((cell true N:ℝ)+1)/D)) = r*x := by
    simpa using hz (cell true N+1)
  simp only [columnOp,marker,bottom,topY,if_true,Bool.false_eq_true,if_false,
    map_add,map_sub,phase_atom,hh,hz,hq,if_neg e]
  abel

theorem period_end (hg : HeightRule g r)
    (he : act (phase g (r*((N:ℝ)+1)) (0 - columnOp ((N:ℝ)+1) true N)) (reflected Λ) = 0) :
    HasPeriod Λ := by
  rw [map_sub,map_zero,end_pair hg] at he
  have hn : bottom true N true ≠ topY true N false := by
    simp only [bottom,topY,if_true,Bool.false_eq_true,if_false,last_column.2.2.1,last_column.2.2.2,
      parameters.2.1,parameters.2.2.2]
    norm_num
  apply period_markers (x := (N:ℝ)+1) hn
  funext x
  have e := congrFun he x
  rw [act_sub,act_zero,Pi.zero_apply,zero_sub,neg_eq_zero] at e
  exact e

end PlanarTiling.Shift
