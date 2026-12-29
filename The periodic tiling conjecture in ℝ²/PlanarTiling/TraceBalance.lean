import PlanarTiling.ColumnJumps
import PlanarTiling.Step

/-! Restriction to the irrational cut makes the vertical jumps agree.
The possible additive constant remains to be determined. -/
noncomputable section
namespace PlanarTiling.Splice
open PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}
variable {t s : Bool} {a b : Plane}

private theorem zero_apply {G ι : Type} [AddCommGroup G] [Fintype ι]
    (p : ι → GR G) (g : G) (h : ∑ i, p i = 0) : ∑ i, p i g = 0 := by
  rw [← at_sum,h]
  rfl

theorem jump_eq (hc : Covers starTile Λ) (B : Cell Λ) (x y : ℝ) :
    traceJump Λ false x y = traceJump Λ true x y := by
  obtain ⟨ρ,hρ,h₁,hα⟩ := B.exists_label hc
  have hind : det ((B.d,B.s) : Plane) ((0,B.h) : Plane) ≠ 0 := by
    simpa [det] using mul_ne_zero B.dpos.ne' B.hpos.ne'
  obtain ⟨f,hf⟩ := horizontal_axis_label (s := B.s) (t := B.h) hρ
  have hcut := separated_corners hc hind B.hor B.ver f (ρ alpha)
  rw [cut_restriction h₁ (by rw [hα]; norm_num) hf,Finset.mul_sum] at hcut
  have ev := zero_apply (ι := RectIndex) _
    (proj (B.d,B.s) (0,B.h) ((x,y)+(alpha,0))) hcut
  have he : ∑ i : RectIndex,
      (if (rectEdge i).1 then jump Λ (x,y) (rectEdge i) else -jump Λ (x,y) (rectEdge i)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) ev
    intro i _
    exact (cut_eval B.hor B.ver _ (x,y) (rectEdge i)).symm
  rw [byColumn] at he
  change (∑ n : Col false, (-jump Λ (x,y) (false,n.val,false) +
      -jump Λ (x,y) (false,n.val,true))) +
    (∑ n : Col true, (jump Λ (x,y) (true,n.val,false) +
      jump Λ (x,y) (true,n.val,true))) = 0 at he
  simp only [← neg_add,Finset.sum_neg_distrib] at he
  exact (trace_as_edges Λ false x y).trans ((neg_add_eq_zero.mp he).trans
    (trace_as_edges Λ true x y).symm)

theorem no_jumps {α : Type} (f : ℝ → α)
    (h : ∀ y, ∀ᶠ r in 𝓝[>] (0:ℝ), f (y+r) = f y ∧ f (y-r) = f y) (x y : ℝ) :
    f x = f y := by
  have hloc (z : ℝ) : ∀ᶠ w in 𝓝 z, f w = f z := by
    obtain ⟨r,hr,hw⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h z))
    filter_upwards [Metric.ball_mem_nhds z hr] with w hwr
    rw [Metric.mem_ball,Real.dist_eq] at hwr
    rcases lt_trichotomy z w with hl|hl|hl
    · simpa using (hw (y := w-z) (by simpa [Real.dist_eq] using hwr) (sub_pos.mpr hl)).1
    · exact congrArg f hl.symm
    · have hd : dist (z-w) 0 < r := by simpa [Real.dist_eq,abs_sub_comm z w] using hwr
      simpa using (hw hd (sub_pos.mpr hl)).2
  let S := {z | f z = f y}
  have hs : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      exact (hloc z).mono fun w hw he => hz (hw.symm.trans he)
    · apply isOpen_iff_mem_nhds.mpr
      intro z hz
      exact (hloc z).mono fun w hw => hw.trans hz
  exact show x ∈ S by rw [hs.eq_univ ⟨y,rfl⟩]; trivial

theorem trace_difference (hc : Covers starTile Λ) (B : Cell Λ) (x y z : ℝ) :
    bit (Trace Λ false x y) - bit (Trace Λ true x y) =
    bit (Trace Λ false x z) - bit (Trace Λ true x z) := by
  refine no_jumps (fun u => bit (Trace Λ false x u) - bit (Trace Λ true x u)) ?_ y z
  intro w
  filter_upwards [trace_jumps hc false x w,trace_jumps hc true x w] with r h k
  exact ⟨congrArg₂ (· - ·) h.1 k.1, by linarith only [h.2,k.2,jump_eq hc B x w]⟩

end PlanarTiling.Splice
