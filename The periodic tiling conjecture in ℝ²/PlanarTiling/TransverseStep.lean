import PlanarTiling.StepMultiples

/-! A single common step can be chosen transverse to all the
finitely many directions. A second independent period is obtained
by clearing denominators in the final sampled array. -/
noncomputable section
namespace PlanarTiling.Average
open Set Function Shift Corner
variable {C : Board} {v : Plane → Plane} {u w d : Plane} {s : Finset Plane}

theorem area_flip (u w : Plane) : areaMap u w = - areaMap w u := by
  change det u w = -det w u
  unfold det
  ring

theorem area_independent (hd : det u w ≠ 0) (hz : d ≠ 0)
    (he : areaMap d w = 0) : areaMap d u ≠ 0 := by
  intro h
  have h1 : areaMap w d = areaMap w 0 := by rw [map_zero,area_flip w d,he,neg_zero]
  have h2 : areaMap u d = areaMap u 0 := by rw [map_zero,area_flip u d,h,neg_zero]
  exact Pattern.separate_rows hd hz h1 h2

theorem choose_transverse (hd : det u w ≠ 0) (hv : ∀ i ∈ s, v i ≠ 0) :
    ∃ n : ℤ, ∀ i ∈ s, areaMap (v i) (u+n • w) ≠ 0 := by
  let bad := fun i => {n : ℤ | areaMap (v i) (u+n • w) = 0}
  have hf (i : Plane) (hi : i ∈ s) : (bad i).Finite := by
    apply Set.Subsingleton.finite
    intro m hm n hn
    change areaMap (v i) (u+m • w) = 0 at hm
    change areaMap (v i) (u+n • w) = 0 at hn
    rw [map_add,map_zsmul,zsmul_eq_mul] at hm hn
    by_cases he : areaMap (v i) w = 0
    · rw [he,mul_zero,add_zero] at hm
      exact (area_independent hd (hv _ hi) he hm).elim
    exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ he (add_left_cancel (hm.trans hn.symm)))
  have hh := s.finite_toSet.biUnion (t := bad) hf
  obtain ⟨n,_,hn⟩ := (infinite_univ : (univ : Set ℤ).Infinite).exists_notMem_finite hh
  exact ⟨n,fun i hi h => hn (mem_biUnion (show i ∈ (s : Region) from hi) (show n ∈ bad i from h))⟩

theorem Board.transverse (h : C.E.Nonempty) (hv : ∀ i ∈ s, v i ∈ C.allowed)
    (hn : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0)
    (hu : u ∈ C.allowed) (hw : w ∈ C.allowed) (hd : det u w ≠ 0)
    (h0 : ∀ i ∈ s, v i ≠ 0) :
    ∃ d ∈ C.allowed, Shared s v d ∧ ∀ i ∈ s, areaMap (v i) d ≠ 0 := by
  obtain ⟨n,he⟩ := choose_transverse hd h0
  have hx := C.allowed.add_mem hu (C.allowed.zsmul_mem hw n)
  obtain ⟨m,hm,hs⟩ := Board.pairs h hv hn hx
  exact ⟨_,C.allowed.nsmul_mem hx m,hs,fun i hi => area_nsmul_ne (he i hi) hm⟩

theorem Filling.period_multiple {b : Weight} {H : Plane → Weight}
    (F : Filling C s v d b H) (h : C.E.Nonempty)
    (hn : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0) (hu : u ∈ C.allowed) :
    ∃ m : ℕ, 0 < m ∧ Periodic (filled s v d b H) (m • u) := by
  obtain ⟨a,ha,h1⟩ := Board.pairs h F.step hn hu
  have he i hi := Board.index h (F.step i hi) F.permit hu (F.transverse _ hi)
  obtain ⟨k,hk,h2⟩ := simultaneously s (fun i n => n • u ∈ lattice (v i) d) he
    (fun _ _ n k hm => by dsimp only; rw [mul_smul]; exact (spanL _ _).nsmul_mem hm k)
  refine ⟨k*a,Nat.mul_pos hk ha,F.filled_period ?_ ?_⟩
  · rw [mul_smul]
    exact h1.nsmul k
  intro i hi
  rw [mul_comm,mul_smul]
  exact (spanL _ _).nsmul_mem (h2 i hi) a

end PlanarTiling.Average
