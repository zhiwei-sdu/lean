import PlanarTiling.TraceBalance
import PlanarTiling.Arcs

/-! Testing a single residue class of abscissae excludes a nonzero constant
of integration in the vertical count. -/
noncomputable section
namespace PlanarTiling.Splice
open PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}
variable {t s : Bool} {a b : Plane}

def residue (d x z : ℝ) : ℤ := bit (∃ k : ℤ, x = z + k*d)

theorem residue_period (d x : ℝ) : Function.Periodic (residue d x) d := by
  intro z
  refine congrArg bit (propext ?_)
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1,by push_cast; linarith⟩
  rintro ⟨k,hk⟩
  exact ⟨k-1,by push_cast; linarith⟩

theorem represent_center (B : Cell Λ) (ha : a ∈ Λ) :
    ∃ b : B.Idx, ∃ k : ℤ, a.1 = b.val.1 + k*B.d := by
  let k := ⌊a.1/B.d⌋
  let u := a + -(k • ((B.d,B.s):Plane))
  have hu : u ∈ Λ := ((B.hor.int_mul k).neg a).mp ha
  have he : u.1 = wrap B.d a.1 := by simp [u,k,wrap,zsmul_eq_mul,sub_eq_add_neg]
  let b : Plane := (u.1,wrap B.h u.2)
  have hb : b ∈ B.pts := (B.mem _).mpr
    ⟨(B.wrap_mem u.1 u.2).mpr hu,he.symm ▸ wrap_in B.dpos a.1,wrap_in B.hpos _⟩
  refine ⟨⟨b,hb⟩,k,?_⟩
  change a.1 = u.1 + k*B.d
  rw [he,wrap]
  exact (sub_add_cancel _ _).symm

theorem sample_zero (B : Cell Λ) (t : Bool) (x : ℝ) :
    B.sample t (residue B.d x) = 0 ↔ ¬ ∃ y, Trace Λ t x y := by
  have hn (z : ℝ) : 0 ≤ residue B.d x z := by unfold residue bit; split <;> decide
  unfold Cell.sample
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hn _))]
  constructor
  · rintro he ⟨y,n,a,ha,hx,_⟩
    obtain ⟨b,k,hk⟩ := represent_center B ha
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hn _)).mp
      (he b (Finset.mem_univ _)) n (Finset.mem_univ _)
    have hh' : ∃ l : ℤ, x = b.val.1 + n.val + l*B.d := ⟨k,by linarith⟩
    rw [residue,bit_yes hh'] at hh
    contradiction
  intro h a _
  refine Finset.sum_eq_zero fun n _ => bit_no ?_
  rintro ⟨k,hk⟩
  let b := a.val + k • ((B.d,B.s):Plane)
  have hb : b ∈ Λ := (B.hor.int_mul k _).mp (B.rep a).1
  apply h
  refine ⟨bottom t n.val false + b.2,n,b,hb,?_,Or.inl ?_⟩
  · dsimp only [b,Prod.fst_add]
    rw [Prod.smul_fst,zsmul_eq_mul]
    linarith
  rw [add_sub_cancel_right]
  exact left_mem_Ico.mpr (first_strict t n.val (Col.le n))

theorem trace_nonempty (hc : Covers starTile Λ) (B : Cell Λ) (x : ℝ) :
    (∃ y, Trace Λ false x y) ↔ ∃ y, Trace Λ true x y := by
  apply not_iff_not.mp
  rw [← sample_zero B,← sample_zero B,B.sample_eq hc (residue_period B.d x)]

theorem trace_equal (hc : Covers starTile Λ) (B : Cell Λ) (x y : ℝ) :
    Trace Λ false x y ↔ Trace Λ true x y := by
  have hn := trace_nonempty hc B x
  constructor
  · intro h
    by_contra h'
    obtain ⟨z,hz⟩ := hn.mp ⟨y,h⟩
    have H := trace_difference hc B x y z
    rw [bit_yes h,bit_no h',bit_yes hz] at H
    unfold bit at H
    split at H <;> omega
  intro h
  by_contra h'
  obtain ⟨z,hz⟩ := hn.mpr ⟨y,h⟩
  have H := trace_difference hc B x y z
  rw [bit_no h',bit_yes h,bit_yes hz] at H
  unfold bit at H
  split at H <;> omega

theorem trace_switch (hc : Covers starTile Λ) (B : Cell Λ)
    (h : Trace Λ t x y) (s : Bool) : Trace Λ s x y := by
  cases t <;> cases s
  · exact h
  · exact (trace_equal hc B x y).mp h
  · exact (trace_equal hc B x y).mpr h
  · exact h

end PlanarTiling.Splice
