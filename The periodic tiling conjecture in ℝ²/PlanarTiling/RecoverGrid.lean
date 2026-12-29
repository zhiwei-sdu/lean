import PlanarTiling.RepeatedStep

/-! Recover the support outside the cosets meeting a difference,
then descend through repeated differences one step at a time. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}

def Covered (u : ℝ → ℝ) (b : ℝ) := ∃ D : Set ℝ, D.Finite ∧ OnGrid (support u) D b

theorem grid_move {x : ℝ} (hx : x ∈ grid D b) (k : ℤ) :
    x + k*b ∈ grid D b := by
  obtain ⟨y,hy,m,rfl⟩ := hx
  exact ⟨y,hy,m+k,by rw [Int.cast_add,add_mul,add_assoc]⟩

theorem outside_constant (he : OnGrid (support (LineMass.jump (-b) u)) D b)
    (hx : x ∉ grid D b) (k : ℤ) : u (x+k*b) = u x := by
  let g := fun i : ℤ => u (x+i*b)
  have hp : Periodic g 1 := by
    intro i
    have h0 : LineMass.jump (-b) u (x+((i+1:ℤ):ℝ)*b) = 0 := by
      by_contra hn
      have h := grid_move (D := D) (b := b) (x := x+((i+1:ℤ):ℝ)*b) (he _ hn) (-(i+1))
      rw [Int.cast_neg,neg_mul,add_neg_cancel_right] at h
      exact hx h
    have e := sub_eq_zero.mp h0
    change u _ = u (x+i*b)
    rw [e]
    congr 1
    push_cast
    ring
  simpa only [g,smul_eq_mul,Int.cast_id,mul_one,zero_add,Int.cast_zero,zero_mul,add_zero]
    using hp.zsmul k 0

theorem recover_one (hb : 0 < b) (hu : LocFinite (support u))
    (he : Covered (LineMass.jump (-b) u) b) : Covered u b := by
  obtain ⟨D,hd,hs⟩ := he
  refine ⟨D ∪ (support u ∩ Ico 0 b),hd.union (hu _ (isBounded_Ico _ _)),?_⟩
  intro x hx
  by_cases hg : x ∈ grid D b
  · obtain ⟨y,hy,n,hn⟩ := hg
    exact ⟨y,Or.inl hy,n,hn⟩
  obtain ⟨n,hn,_⟩ := Strip.offset_unique hb x
  have hw : x+n*b ∈ support u := (outside_constant hs hg n).trans_ne hx
  exact ⟨_,Or.inr ⟨hw,hn⟩,-n,by rw [Int.cast_neg,neg_mul,add_neg_cancel_right]⟩

theorem recover_grid (hb : 0 < b) (hu : Tame u) (he : Covered (diff b n u) b) :
    Covered u b := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [diff_next] at he
    exact ih (recover_one hb (diff_tame hu b n).1 he)

theorem change_grid (hr : Related h b) (he : Covered u h) : Covered u b := by
  obtain ⟨m,k,hm,_,heq⟩ := hr
  obtain ⟨D,hd,hs⟩ := he
  let A := Ico (0:ℤ) |m|
  refine ⟨D + (fun i : ℤ => (i:ℝ)*h) '' A,hd.add ((finite_Ico _ _).image _),?_⟩
  intro x hx
  obtain ⟨y,hy,n,rfl⟩ := hs _ hx
  have ht : n % m ∈ A := ⟨Int.emod_nonneg _ hm,Int.emod_lt_abs _ hm⟩
  refine ⟨_,add_mem_add hy (mem_image_of_mem _ ht),(n/m)*k,?_⟩
  rw [Int.cast_mul,mul_assoc,← heq]
  have e : (n:ℝ) = (n%m:ℤ) + ((n/m:ℤ):ℝ)*m := by
    exact_mod_cast (Int.emod_add_mul_ediv n m).symm.trans (by rw [mul_comm m])
  linear_combination h * e

end PlanarTiling.Frequency
