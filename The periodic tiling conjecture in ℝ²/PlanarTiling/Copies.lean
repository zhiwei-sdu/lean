import PlanarTiling.Cell

/-! Exactly four copies of the rectangular list of representatives suffice
to test coverage in the original cell, even for an arbitrary shear. -/
noncomputable section
namespace PlanarTiling.Cycle.Cell
open Set Masks
variable {Λ : Region} (B : Cell Λ)

def X (a : B.Idx) (b : Bool) : ℝ := a.val.1 - off b B.d
def Y (a : B.Idx) (b : Bool) : ℝ := wrap B.h (a.val.2 - off b B.s)

theorem Y_in (a : B.Idx) (b : Bool) : B.Y a b ∈ Ico 0 B.h := wrap_in B.hpos _

def copy (a : B.Idx) (b j : Bool) : Plane :=
  (B.X a b,B.Y a b - off j B.h)

theorem copy_mem (a : B.Idx) (b j : Bool) : B.copy a b j ∈ Λ := by
  rw [copy,B.down_mem,Y,B.wrap_mem,← B.shift_mem b]
  simpa [X] using (B.rep a).1

theorem undo (y s : ℝ) (hy : y ∈ Ico 0 B.h) :
    wrap B.h (wrap B.h (y-s) + s) = y := by
  rw [wrap_add B.hpos,sub_add_cancel,wrap_id B.hpos hy]

theorem copy_unique {a a' : B.Idx} {b b' j j' : Bool}
    (he : B.copy a b j = B.copy a' b' j') : a = a' ∧ b = b' ∧ j = j' := by
  obtain ⟨eb,ex⟩ := side_unique (a := b) (b := b') (B.rep a).2.1 (B.rep a').2.1
    (congrArg Prod.fst he)
  obtain ⟨ej,ey⟩ := side_unique (a := j) (b := j') (B.Y_in a b) (B.Y_in a' b')
    (congrArg Prod.snd he)
  subst b'
  have e := congrArg (fun y => wrap B.h (y + off b B.s)) ey
  dsimp only [Y] at e
  rw [B.undo _ _ (B.rep a).2.2,B.undo _ _ (B.rep a').2.2] at e
  exact ⟨Subtype.ext (Prod.ext ex e),rfl,ej⟩

theorem copy_exists {p : Plane} (hp : p ∈ Λ)
    (hx : p.1 ∈ Ico (-B.d) B.d) (hy : p.2 ∈ Ico (-B.h) B.h) :
    ∃ (a : B.Idx) (b j : Bool), B.copy a b j = p := by
  obtain ⟨b,hb⟩ := side_exists hx
  obtain ⟨j,hj⟩ := side_exists hy
  let x := p.1+off b B.d
  let y := p.2+off j B.h
  have hm : (p.1,y) ∈ Λ := by
    rw [← B.down_mem j]
    simpa [y] using hp
  have hh : (x,wrap B.h (y+off b B.s)) ∈ Λ :=
    (B.wrap_mem _ _).mpr ((B.shift_mem b _ _).mpr hm)
  let a : B.Idx := ⟨(x,wrap B.h (y+off b B.s)),
    (B.mem _).mpr ⟨hh,hb,wrap_in B.hpos _⟩⟩
  refine ⟨a,b,j,Prod.ext ?_ ?_⟩
  · exact add_sub_cancel_right _ _
  · change wrap B.h (wrap B.h (y+off b B.s) - off b B.s) - off j B.h = p.2
    rw [sub_eq_add_neg _ (off b B.s),wrap_add B.hpos,add_neg_cancel_right,wrap_id B.hpos hj]
    exact add_sub_cancel_right _ _

theorem star_bound {p : Plane} (hp : p ∈ starTile) :
    p.1 ∈ Ico 0 B.d ∧ p.2 ∈ Ico 0 B.h := by
  obtain ⟨i,hi⟩ := (rect_exists _).mp hp
  obtain ⟨⟨t,n⟩,j⟩ := i
  have x : leftX t n ≤ p.1 ∧ p.1 < rightX t n := hi.1
  have y : bottom t n j ≤ p.2 ∧ p.2 < topY t n j := hi.2
  have k := column_heights t n (Col.le n) j
  have l : (n.val:ℝ) ≤ N := by exact_mod_cast Col.le n
  have r : (0:ℝ) ≤ n.val := Nat.cast_nonneg _
  have w := B.wide
  have h := B.tall
  have ha := alpha_range
  cases t <;> simp only [leftX,rightX,height,Bool.false_eq_true,if_true,if_false] at x k <;>
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem covering_copy {x p : Plane} (hx : x.1 ∈ Ico 0 B.d) (hy : x.2 ∈ Ico 0 B.h)
    (hp : p ∈ Λ) (hu : x-p ∈ starTile) :
    ∃ (a : B.Idx) (b j : Bool), B.copy a b j = p := by
  have e := B.star_bound hu
  simp only [mem_Ico,Prod.fst_sub,Prod.snd_sub] at e hx hy
  apply B.copy_exists hp <;> constructor <;> linarith

end PlanarTiling.Cycle.Cell
