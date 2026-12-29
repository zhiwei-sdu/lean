import PlanarTiling.Board

/-! Change from row actions of integer masks to finite sums over
candidate sites. Higher differences can be removed after this step. -/
noncomputable section
namespace PlanarTiling.Average
open Set Function Shift
variable {C : Board} {B : Config} {f : Weight} {u d z : Plane} {k : ℕ}

theorem Board.Meets.project (h : C.Meets f) (hb : Bdd f) (hu : u ∈ C.allowed) :
    C.Meets (Average.project u f) := by
  intro x z hz
  have he (n : ℤ) : ∑ a ∈ C.sites x, trace f (a+z) u n = (C.G x : ℝ) := by
    simpa only [trace,add_assoc] using h x _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hu n))
  have hh := mean_sum (C.sites x) (u := fun a => trace f (a+z) u) (fun _ _ => hb.trace _ _)
  rw [funext he,mean_const] at hh
  exact hh.symm

theorem Board.row_from_int (hs : support B ⊆ C.E) (hd : d ∈ C.allowed)
    (hr : RowInvariant u (lamp C.Ω) B d) : C.RowStable u d (realOf B) := by
  intro x t z hz
  have hs' := Board.support_move hs hd
  have h1 := C.row_sites (Board.support_move hs' hz) x u t
  have h2 := C.row_sites (Board.support_move hs hz) x u t
  have he (M : Config) : rowPart u (lamp C.Ω) (move M z) t x =
      rowPart u (lamp C.Ω) M (t+areaMap u z) (x+z) := rowPart_move _ _ _ _ _ _
  rw [he,hr] at h1
  rw [he] at h2
  simp only [realOf,← Int.cast_sum]
  exact congrArg Int.cast (h1.symm.trans h2)

theorem Board.RowStable.period (h : C.RowStable u d f) (hd : d ∈ C.allowed)
    (x : Plane) (t : ℝ) (hz : z ∈ C.allowed) (n : ℤ) :
    ∑ a ∈ C.row x u t, f (a+z+n • d) = ∑ a ∈ C.row x u t, f (a+z) := by
  have hp : Periodic (fun i : ℤ => ∑ a ∈ C.row x u t, f (a+z+i • d)) 1 := by
    intro i
    simpa only [add_smul,one_zsmul,add_assoc] using
      h x t _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hd i))
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one,zero_smul,add_zero] using hp.zsmul_eq n

theorem Board.RowStable.nsmul (h : C.RowStable u d f) (hd : d ∈ C.allowed)
    (m : ℕ) : C.RowStable u (m • d) f := by
  intro x t z hz
  simpa only [natCast_zsmul] using h.period hd x t hz (m:ℤ)

theorem drop_sum {ι : Type*} (s : Finset ι) (g : ι → Series) (k : ℕ) :
    drop1^[k] (fun n => ∑ i ∈ s, g i n) = fun n => ∑ i ∈ s, drop1^[k] (g i) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext n
    simp only [iterate_succ_apply',ih,drop1,Finset.sum_sub_distrib]

theorem Board.RowStable.lower {m : ℕ} (h : C.RowStable u (m • d) ((fall d)^[k] f))
    (hd : d ∈ C.allowed) (hb : Bdd f) : C.RowStable u (m • d) f := by
  intro x t z hz
  let H := fun a => trace f (a+z) d
  have he : Periodic (drop1^[k] (fun n => ∑ a ∈ C.row x u t, H a n)) (m:ℤ) := by
    rw [drop_sum]
    intro n
    have ht := h x t _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hd n))
    have htr (a : Plane) : drop1^[k] (H a) = trace ((fall d)^[k] f) (a+z) d :=
      ((fall_trace (a+z) d).iterate_right k f).symm
    simpa only [htr,trace,add_smul,natCast_zsmul,add_assoc] using ht
  have hh := drop_periodic (Bdd.sum (C.row x u t) (f := H) (fun _ _ => hb.trace _ _)) he 0
  simpa only [H,trace,zero_add,natCast_zsmul,zero_smul,add_zero] using hh

end PlanarTiling.Average
