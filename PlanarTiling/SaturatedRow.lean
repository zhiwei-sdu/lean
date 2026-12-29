import PlanarTiling.PhasePartners

/-! An active site saturates every incident row. Candidates off
that row must have zero projected weight throughout a progression. -/
noncomputable section
namespace PlanarTiling.Average.Pattern
open Function Set Shift
variable {C : Board} (P : Pattern C) {i j p x b : Plane} {t : ℝ} {m : ℕ}

theorem row_ge_one (hi : i ∈ P.s) (hp : P.Active i p)
    (hx : p ∈ C.row x (P.v i) t) (hm : 0 < m)
    (he : C.RowStable (P.v i) (m • P.d) (P.h i)) :
    1 ≤ ∑ a ∈ C.row x (P.v i) t, P.h i a := by
  apply Phase.dense_upper (H := trace (P.h i) p (m • P.d))
    (P.active_dense hi p hp hm) (fun _ => (P.h_range i _).1)
  intro n
  have hh := he.period (C.allowed.nsmul_mem P.permitted m) x t C.allowed.zero_mem n
  simp only [add_zero] at hh
  rw [← hh]
  exact Finset.single_le_sum (f := fun a => P.h i (a+n • (m • P.d))) (fun _ _ => (P.h_range i _).1) hx

theorem off_row (hi : i ∈ P.s) (hp : P.Active i p)
    (hx : p ∈ C.row x (P.v i) t) (hb : b ∈ C.sites x)
    (hn : areaMap (P.v i) b ≠ t) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℤ, P.h i (b+n • (m • P.d)) = 0 := by
  obtain ⟨m,hm,he⟩ := P.row_period hi
  refine ⟨m,hm,fun n => ?_⟩
  let R := C.row x (P.v i) t
  have h0 := P.row_ge_one hi hp hx hm he
  have hd := C.allowed.nsmul_mem P.permitted m
  have hh := he.period hd x t C.allowed.zero_mem n
  simp only [add_zero] at hh
  have hu : (C.G x : ℝ) ≤ 1 := by
    rcases C.target x with h|h <;> rw [h] <;> norm_num
  have hsub : insert b R ⊆ C.sites x :=
    Finset.insert_subset hb (Finset.filter_subset _ _)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => P.h i (a+n • (m • P.d)))
    hsub (fun _ _ _ => (P.h_range i _).1)
  have h2 : b ∉ R := fun h => hn (Board.row_iff.mp h).2
  rw [Finset.sum_insert h2,P.meets hi x _ (C.allowed.zsmul_mem hd n)] at h1
  change _ + ∑ a ∈ C.row x (P.v i) t, P.h i (a+n • (m • P.d)) ≤ _ at h1
  rw [hh] at h1
  exact le_antisymm (by linarith) (P.h_range i _).1

theorem separate_rows {u v : Plane} (hd : det u v ≠ 0) (hne : b ≠ p)
    (hv : areaMap v b = areaMap v p) : areaMap u b ≠ areaMap u p := by
  intro hu
  have h0 (y : Plane) : det y v = -areaMap v y := by
    change det y v = -det v y
    unfold det
    ring
  have h : coords u v b = coords u v p := by
    simp only [coords,h0 b,h0 p,hv]
    exact Prod.ext rfl (congrArg (· / det u v) hu)
  exact hne ((frame_coords hd b).symm.trans ((congrArg (frame u v) h).trans (frame_coords hd p)))

theorem partner_zero (hi : i ∈ P.s) (hp : P.Active i p) :
    ∃ j ∈ P.s, j ≠ i ∧ ∃ b, P.Active j b ∧
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℤ, P.h i (b+n • (m • P.d)) = 0 := by
  obtain ⟨j,hj,hne,hp'⟩ := P.same_site hi hp
  obtain ⟨a,ha⟩ := C.tile_point
  have hx : p ∈ C.sites (a+p) := Board.site_iff.mpr ⟨P.active_mem hi hp,by rwa [add_sub_cancel_right]⟩
  obtain ⟨b,hb,hb',hact⟩ := P.same_row hj hp' (Board.row_iff.mpr ⟨hx,rfl⟩)
  obtain ⟨h1,h2⟩ := Board.row_iff.mp hb
  exact ⟨j,hj,hne,b,hact,P.off_row hi hp (Board.row_iff.mpr ⟨hx,rfl⟩)
    h1 (separate_rows (P.independent _ hi _ hj hne) hb' h2)⟩

end PlanarTiling.Average.Pattern
