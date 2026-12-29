import PlanarTiling.Pattern

/-! The row contribution of each directional projection is periodic
along a positive multiple of d. The same signed product controls its
phase on every arithmetic line, with no integrality assumption on h. -/
noncomputable section
namespace PlanarTiling.Average
open Set Function Shift
namespace Pattern
variable {C : Board} (P : Pattern C) {i : Plane}

theorem higher (hi : i ∈ P.s) {d : Plane} {w : Plane → Plane}
    (ha : Aligned (P.s.erase i) P.v w (P.v i) d) (x : Plane) (n : ℤ) :
    drop1^[(P.s.erase i).card] (trace (P.h i) x d) n =
      realOf (Shift.piece P.B (P.s.erase i) w) (x+n • d) := by
  have he := (fall_trace x d).iterate_right (P.s.erase i).card (P.h i)
  rw [← he]
  unfold h
  rw [ha.identity hi P.kill P.binary.limited]
  rfl

theorem polynomial (hi : i ∈ P.s) (x : Plane) :
    Phase.deriv^[(P.s.erase i).card] (phase (trace (P.h i) x P.d)) = 0 := by
  obtain ⟨w,hw⟩ := P.shared.align hi
  apply phase_drop
  funext n
  rw [phase,P.higher hi hw,realOf,Phase.frac_int]
  rfl

theorem row_period (hi : i ∈ P.s) :
    ∃ m : ℕ, 0 < m ∧ C.RowStable (P.v i) (m • P.d) (P.h i) := by
  obtain ⟨w,hw⟩ := P.shared.align hi
  let M := Shift.piece P.B (P.s.erase i) w
  have hs : support M ⊆ C.E := Board.support_piece P.sites (P.aligned_allowed hw)
  have hx : Axial (P.v i) M :=
    ⟨P.step_ne hi,piece_dilate_inv hi P.kill hw.mult,C.sites_local.mono hs⟩
  have hm : Limited M := P.binary.limited.act _
  have hz : Invariant (conv (lamp C.Ω) M) P.d :=
    Board.conv_piece P.sites P.exact_cover (P.aligned_allowed hw) P.permitted
  have ht (n : ℕ) := Board.support_move hs (C.allowed.nsmul_mem P.permitted n)
  obtain ⟨m,hp,hrow⟩ := hx.repeated_rows hm C.lamp_bounded (show Limited _ from
    ⟨1,lamp_bound C.Ω⟩) hz C.sites_local ht
  refine ⟨m,hp,Board.RowStable.lower (k := (P.s.erase i).card) ?_ P.permitted (P.h_bdd i)⟩
  unfold h
  rw [hw.identity hi P.kill P.binary.limited]
  exact Board.row_from_int hs (C.allowed.nsmul_mem P.permitted _) hrow

theorem active_dense (hi : i ∈ P.s) (x : Plane)
    (he : ¬ Phase.Cyclic (phase (trace (P.h i) x P.d))) {m : ℕ} (hm : 0 < m) :
    DenseRange (phase (trace (P.h i) x (m • P.d))) := by
  have h : phase (trace (P.h i) x (m • P.d)) =
      Phase.sample m (phase (trace (P.h i) x P.d)) := by
    funext n
    simp only [phase,trace,Phase.sample,mul_comm (m:ℤ) n,mul_smul,natCast_zsmul]
  rw [h]
  exact Phase.dense_samples (P.polynomial hi x) he hm

end Pattern
end PlanarTiling.Average
