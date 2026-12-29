import PlanarTiling.RowSampling
import PlanarTiling.LatticeReduction

/-! Two elementary uses of finite residues. Each difference step
has a positive multiple preserving the target. Every pair of
independent allowed periods has finite index among allowed shifts
of a nonempty locally finite candidate set. -/
noncomputable section
namespace PlanarTiling
open Function Set Shift Corner
open scoped Pointwise
namespace Shift
variable {L : AddSubgroup Plane} {S : Region} {x u : Plane} {B : Config}

theorem Residues.line_multiple (hr : Residues L S) (hx : line x u ⊆ S) :
    ∃ n : ℕ, 0 < n ∧ n • u ∈ L := by
  classical
  obtain ⟨R,hR,h⟩ := hr
  choose r he hm using fun n : ℤ => h _ (hx (show x+n • u ∈ line x u from ⟨n,rfl⟩))
  have hh : MapsTo r univ R := fun n _ => he n
  obtain ⟨m,_,n,_,hne,eq⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo hh hR
  have e := L.sub_mem (hm m) (hm n)
  rw [eq,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,sub_eq_add_neg,← sub_zsmul] at e
  refine ⟨(m-n).natAbs,Int.natAbs_pos.mpr (sub_ne_zero.mpr hne),?_⟩
  rw [← natCast_zsmul,Int.natCast_natAbs]
  rcases le_total 0 (m-n) with hp|hp
  · rwa [abs_of_nonneg hp]
  · rw [abs_of_nonpos hp,neg_zsmul]
    exact L.neg_mem e

theorem Residues.piece (hr : Residues L (support B)) (s : Finset Plane) (v : Plane → Plane) :
    Residues L (support (Shift.piece B s v)) := by
  obtain ⟨R,hR,h⟩ := hr
  let T : Region := ↑(differences s v).support
  have ht : T.Finite := Finset.finite_toSet _
  refine ⟨R-T,hR.sub ht,fun x hx => ?_⟩
  rw [mem_support,Shift.piece,as_sum] at hx
  obtain ⟨a,ha,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨y,hy,hh⟩ := h (x+a) (right_ne_zero_of_mul he)
  exact ⟨y-a,sub_mem_sub hy ha,by rwa [sub_sub_eq_add_sub]⟩

theorem Shortest.allowed_multiple {s : Finset Plane} {v : Plane → Plane} {i : Plane}
    (h : Shortest B s v) (hr : Residues L (support B)) (hi : i ∈ s) :
    ∃ n : ℕ, 0 < n ∧ n • v i ∈ L := by
  obtain ⟨x,hx⟩ := support_nonempty_iff.mpr (h.erase_ne hi)
  exact (hr.piece _ _).line_multiple ((h.invariant hi).progression hx)

end Shift
namespace Average
variable {C : Board} {v : Plane → Plane} {d u w : Plane} {s : Finset Plane}

theorem Board.index (h : C.E.Nonempty) (hu : u ∈ C.allowed) (hw : w ∈ C.allowed)
    (hp : d ∈ C.allowed) (hd : det u w ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m • d ∈ lattice u w := by
  have hr : Residues (spanL u w) C.E := by
    refine ⟨_,C.sites_local _ (domain_bdd u w),fun x hx => ?_⟩
    obtain ⟨y,hy,a,b,rfl⟩ := domain_rep hd hu.1 hw.1 hx
    exact ⟨y,hy,a,b,by abel⟩
  obtain ⟨x,hx⟩ := h
  apply hr.line_multiple (x := x)
  rintro _ ⟨k,rfl⟩
  exact (hp.1.int_mul k x).mp hx

theorem Board.pairs (h : C.E.Nonempty) (hv : ∀ i ∈ s, v i ∈ C.allowed)
    (hn : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0) (hd : d ∈ C.allowed) :
    ∃ m : ℕ, 0 < m ∧ Shared s v (m • d) := by
  let E := fun i j (m : ℕ) => j ≠ i → m • d ∈ lattice (v i) (v j)
  have hmul (i j : Plane) (n k : ℕ) (he : E i j n) : E i j (k*n) := by
    intro hne
    rw [mul_smul]
    exact (spanL _ _).nsmul_mem (he hne) k
  apply simultaneously s (fun i m => ∀ j ∈ s, E i j m)
  · intro i hi
    apply simultaneously s (E i) _ (fun j _ => hmul i j)
    intro j hj
    by_cases he : j = i
    · exact ⟨1,one_pos,fun h => (h he).elim⟩
    obtain ⟨m,hm,hh⟩ := Board.index h (hv _ hi) (hv _ hj) hd (hn i hi j hj he)
    exact ⟨m,hm,fun _ => hh⟩
  exact fun i _ m k he j hj => hmul _ _ _ _ (he j hj)

end Average
end PlanarTiling
