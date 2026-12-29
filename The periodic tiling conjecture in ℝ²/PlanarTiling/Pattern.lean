import PlanarTiling.BoardRows

/-! An array, its difference directions, and a common transverse
step. All shifts used below preserve the target and the candidate set. -/
noncomputable section
namespace PlanarTiling.Average
open Set Function Shift

structure Pattern (C : Board) where
  B : Config
  s : Finset Plane
  v : Plane → Plane
  d : Plane
  binary : Binary B
  sites : support B ⊆ C.E
  exact_cover : conv (lamp C.Ω) B = C.G
  kill : Shift.piece B s v = 0
  allowed : ∀ i ∈ s, v i ∈ C.allowed
  permitted : d ∈ C.allowed
  shared : Shared s v d
  transversal : ∀ i ∈ s, areaMap (v i) d ≠ 0
  independent : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0

variable {C : Board} {B : Config} {s : Finset Plane} {w : Plane → Plane} {d : Plane}

theorem Board.lamp_bounded (C : Board) : Bornology.IsBounded (support (lamp C.Ω)) := by
  rw [lamp_support]
  exact C.tile_bound

theorem Board.conv_piece (hs : support B ⊆ C.E) (he : conv (lamp C.Ω) B = C.G)
    (hw : ∀ j ∈ s, w j ∈ C.allowed) (hd : d ∈ C.allowed) :
    Invariant (conv (lamp C.Ω) (Shift.piece B s w)) d := by
  induction s using Finset.induction_on with
  | empty => rw [piece_empty,he]; exact hd.2
  | @insert i s hi ih =>
    have ht (j : Plane) (hj : j ∈ s) := hw j (Finset.mem_insert_of_mem hj)
    have hz := hw i (Finset.mem_insert_self _ _)
    have hh := Board.support_piece hs ht
    let M := Shift.piece B s w
    have eq : act (delta (w i)) M = M - move M (w i) := funext (delta_apply _ _)
    have hl : LocFinite (support M) := C.sites_local.mono hh
    have hj : LocFinite (support (move M (w i))) := C.sites_local.mono (Board.support_move hh hz)
    rw [piece_insert _ _ hi,eq]
    intro x
    have hx (y : Plane) : conv (lamp C.Ω) (move M (w i)) y = conv (lamp C.Ω) M (y+w i) :=
      conv_shift _ _ _ _
    rw [conv_sub C.lamp_bounded hl hj,conv_sub C.lamp_bounded hl hj,hx,hx,
      add_right_comm x d,ih ht (x+w i),ih ht x]

namespace Pattern
variable (P : Pattern C) {i : Plane}

def h (i : Plane) : Weight := project (P.v i) (realOf P.B)

theorem bdd : Bdd (realOf P.B) := Bdd.realOf P.binary.limited

theorem h_bdd (i : Plane) : Bdd (P.h i) := P.bdd.project _

theorem h_range (i x : Plane) : P.h i x ∈ Icc (0:ℝ) 1 := by
  apply (mean_bound (f := trace (realOf P.B) x (P.v i)) _).1
  intro n
  rcases P.binary (x+n • P.v i) with he|he <;> simp only [trace,realOf,he] <;> norm_num

theorem h_period (i : Plane) : Periodic (P.h i) (P.v i) := project_period P.bdd _

theorem h_support (hi : i ∈ P.s) : support (P.h i) ⊆ C.E := by
  intro x hx
  by_contra hn
  have he : trace (realOf P.B) x (P.v i) = fun _ => 0 := by
    funext n
    have h0 : P.B (x+n • P.v i) = 0 :=
      notMem_support.mp fun h => hn (((P.allowed i hi).1.int_mul n x).mpr (P.sites h))
    simp only [trace,realOf,h0,Int.cast_zero]
  exact hx (by rw [h,project,he,mean_const])

theorem meets (hi : i ∈ P.s) : C.Meets (P.h i) :=
  (Board.meets_of_eq P.sites P.exact_cover).project P.bdd (P.allowed i hi)

theorem step_ne (hi : i ∈ P.s) : P.v i ≠ 0 := by
  intro h
  apply P.transversal i hi
  rw [h]
  change det 0 P.d = 0
  simp [det]

theorem aligned_allowed (hw : Aligned (P.s.erase i) P.v w (P.v i) d) :
    ∀ j ∈ P.s.erase i, w j ∈ C.allowed := by
  intro j hj
  obtain ⟨a,ha⟩ := hw.mult j hj
  rw [ha]
  exact C.allowed.zsmul_mem (P.allowed j (Finset.mem_of_mem_erase hj)) a

end Pattern
end PlanarTiling.Average
