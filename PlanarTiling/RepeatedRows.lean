import PlanarTiling.RowBridge
import PlanarTiling.Patches

/-! Pigeonhole on the finite patches of a signed array, followed by
the gap theorem. The conclusion concerns the observable contribution
of each row, and does not assert periodicity of the array itself. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter

def RowInvariant (u : Plane) (F B : Config) (d : Plane) : Prop :=
  ∀ t x, rowPart u F (move B d) t x = rowPart u F B t x

variable {u d w : Plane} {F B C : Config} {D : Region}

theorem Invariant.move (hi : Invariant B u) (d : Plane) : Invariant (move B d) u := by
  intro x
  rw [Shift.move,add_right_comm,hi _]
  rfl

theorem Axial.sub (h : Axial u B) (h' : Axial u C) : Axial u (B-C) :=
  ⟨h.ne,fun x => by simp only [Pi.sub_apply,h.inv x,h'.inv x],
    (h.locally.union h'.locally).mono (support_sub B C)⟩

theorem Axial.window_eq (h : Axial u B) (h' : Axial u C)
    (hb : Bornology.IsBounded (support F)) (hl : Limited F)
    {A : ℝ} (hc : CrossBound (areaMap u) A F) (hz : conv F B = conv F C)
    (hw : ∀ a, |areaMap u a| ≤ A → B a = C a) (t : ℝ) (x : Plane) :
    rowPart u F B t x = rowPart u F C t x := by
  have he : conv F (B-C) = 0 := by
    funext y
    rw [conv_sub hb h.locally h'.locally,hz,sub_self,Pi.zero_apply]
  have hs := (h.sub h').row_gap hb hl hc he
    (fun a ha => sub_eq_zero.mpr (hw a ha)) t x
  rwa [rowPart_sub hb h.locally h'.locally,sub_eq_zero] at hs

theorem repeat_patch (hD : LocFinite D) (hs : ∀ n : ℕ, support (move B (n • w)) ⊆ D)
    (hl : Limited B) {W : Region} (hw : Bornology.IsBounded W) :
    ∃ n k : ℕ, 0 < k ∧ ∀ y ∈ W, move B ((n+k) • w) y = move B (n • w) y := by
  obtain ⟨b,hb⟩ := hl
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨g,hg⟩ := compact_patches hD hs (B := b) (fun i x => hb (x+i • w)) l
  obtain ⟨n,hn⟩ := (hg W hw).exists
  have he : ∀ᶠ i in (l : Filter ℕ), n < i :=
    (eventually_gt_atTop n).filter_mono (Ultrafilter.of_le _)
  obtain ⟨m,hm,hm'⟩ := (he.and (hg W hw)).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  exact ⟨n,k,by omega,fun y hy => (hm' y hy).symm.trans (hn y hy)⟩

theorem Axial.repeated_rows (h : Axial u B) (hL : Limited B)
    (hb : Bornology.IsBounded (support F)) (hl : Limited F)
    (hz : Invariant (conv F B) w)
    (hD : LocFinite D) (hs : ∀ n : ℕ, support (move B (n • w)) ⊆ D) :
    ∃ k : ℕ, 0 < k ∧ RowInvariant u F B (k • w) := by
  obtain ⟨A,_,ha⟩ := area_bound hb u
  obtain ⟨W,hW,hw⟩ := seam_window h.ne (A+1)
  obtain ⟨n,k,hk,he⟩ := repeat_patch hD hs hL hW
  have hA (m : ℕ) : Axial u (move B (m • w)) :=
    ⟨h.ne,h.inv.move _,hD.mono (hs m)⟩
  have hv (m : ℕ) : conv F (move B (m • w)) = conv F B := by
    funext x
    unfold Shift.move
    rw [conv_shift,← natCast_zsmul,hz.zsmul _ x]
  have hh (a : Plane) (hh' : |areaMap u a| ≤ A) :
      move B ((n+k) • w) a = move B (n • w) a := by
    obtain ⟨i,hi⟩ := hw a (by linarith)
    have hm (m : ℕ) : move B (m • w) a = move B (m • w) (a-i • u) := by
      simpa only [sub_add_cancel] using (hA m).inv.zsmul i (a-i • u)
    rw [hm (n+k),hm n,he _ hi]
  refine ⟨k,hk,fun t x => ?_⟩
  have hc : CrossBound (areaMap u) A F := fun a ha' => (ha a ha').le
  have e := (hA (n+k)).window_eq (hA n) hb hl hc ((hv _).trans (hv _).symm) hh
    (t-areaMap u (n • w)) (x-n • w)
  have hmv : move B ((n+k) • w) = move (move B (k • w)) (n • w) := by
    funext y
    simp only [move,add_smul,add_assoc]
  rw [hmv] at e
  have hshift (C : Config) (d : Plane) :
      rowPart u F (move C d) (t-areaMap u d) (x-d) = rowPart u F C t x := by
    unfold move
    rw [rowPart_move,sub_add_cancel,sub_add_cancel]
  rwa [hshift,hshift] at e

end PlanarTiling.Shift
