import PlanarTiling.ProjectedRows

/-! Two cancellation tests. A nonperiodic phase has a partner
at the same site in another direction, and a partner in its own
direction on the same row of any incident constraint. -/
noncomputable section
namespace PlanarTiling
open Function Set Shift
namespace Phase
variable {f g : Seq} {ι : Type*} {s : Finset ι} {i : ι} {H : ι → Seq}

theorem Cyclic.add (hf : Cyclic f) (hg : Cyclic g) : Cyclic (f+g) := by
  have h0 := cyclic_of_const (f := 0) (a := 0) rfl
  simpa only [sub_sub_eq_add_sub,sub_zero,zero_sub,sub_neg_eq_add] using hf.sub (h0.sub hg)

theorem cyclic_sum (h : ∀ j ∈ s, Cyclic (H j)) :
    Cyclic (fun n => ∑ j ∈ s, H j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact cyclic_of_const (a := 0) (funext fun n => Finset.sum_empty)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem partner (hi : i ∈ s) (h : ¬Cyclic (H i))
    (hs : Cyclic (fun n => ∑ j ∈ s, H j n)) :
    ∃ j ∈ s, j ≠ i ∧ ¬ Cyclic (H j) := by
  classical
  by_contra! hn
  have h1 := cyclic_sum (s := s.erase i) (H := H)
    (fun j hj => hn j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  apply h
  have he : (fun n => ∑ j ∈ s, H j n) - (fun n => ∑ j ∈ s.erase i, H j n) = H i := by
    funext n
    rw [Pi.sub_apply,← Finset.add_sum_erase _ _ hi,add_sub_cancel_right]
  exact he ▸ hs.sub h1

end Phase
namespace Average.Pattern
variable {C : Board} (P : Pattern C) {i p : Plane}

def Active (i x : Plane) := ¬ Phase.Cyclic (phase (trace (P.h i) x P.d))

theorem same_site (hi : i ∈ P.s) (hp : P.Active i p) :
    ∃ j ∈ P.s, j ≠ i ∧ P.Active j p := by
  apply Phase.partner (H := fun j => phase (trace (P.h j) p P.d)) hi hp
  let c := residual P.s P.v (realOf P.B)
  have hc : Periodic c P.d := residual_period P.bdd (product_integer_zero P.kill) P.shared
  apply Phase.cyclic_of_const (a := -Phase.frac (c p))
  funext n
  have he : realOf P.B (p+n • P.d) = c p + ∑ j ∈ P.s, P.h j (p+n • P.d) := by
    rw [← hc.zsmul n p]
    exact decomposition _ _ _ _
  have hh := congrArg Phase.frac he
  rw [map_add,realOf,Phase.frac_int,map_sum] at hh
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hh.symm)

theorem same_row (hi : i ∈ P.s) (hp : P.Active i p) {x t}
    (hx : p ∈ C.row x (P.v i) t) :
    ∃ b ∈ C.row x (P.v i) t, b ≠ p ∧ P.Active i b := by
  apply Phase.partner (H := fun b => phase (trace (P.h i) b P.d)) hx hp
  obtain ⟨m,hm,he⟩ := P.row_period hi
  refine ⟨m,hm,fun n => ?_⟩
  have hh := he x t _ (C.allowed.zsmul_mem P.permitted n)
  simp only [phase,trace,← map_sum,add_smul,natCast_zsmul,← add_assoc,hh]

theorem active_mem (hi : i ∈ P.s) (hp : P.Active i p) : p ∈ C.E := by
  by_contra hn
  apply hp
  apply Phase.cyclic_of_const (a := 0)
  funext n
  have h : P.h i (p+n • P.d) = 0 :=
    notMem_support.mp fun he => hn ((P.permitted.1.int_mul n p).mpr (P.h_support hi he))
  simp only [phase,trace,h,map_zero]

end Average.Pattern
end PlanarTiling
