import PlanarTiling.ColumnWindow

/-! Recover the one-sided values from the endpoint convention in (2.1). -/
noncomputable section
namespace PlanarTiling.Splice
open PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}
variable {t s : Bool} {a b : Plane}

theorem piece_jumps (hc : Covers starTile Λ) (t : Bool) (x y : ℝ) (i : Col t × Bool) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), bit (HitPiece Λ t x (y+r) i) = bit (HitPiece Λ t x y i) ∧
      bit (HitPiece Λ t x y i) - bit (HitPiece Λ t x (y-r) i) = PieceDelta Λ t x y i := by
  obtain ⟨S,hw,he⟩ := piece_window hc t x y i
  have h := (column_heights t i.1.val (Col.le i.1) i.2).2.1
  have hstep : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ S,
      bit (y+r-a.2 ∈ piece t i.1.val i.2) = bit (y-a.2 ∈ piece t i.1.val i.2) ∧
      bit (y-a.2 ∈ piece t i.1.val i.2) - bit (y-r-a.2 ∈ piece t i.1.val i.2) =
        bit (y-bottom t i.1.val i.2 = a.2) - bit (y-topY t i.1.val i.2 = a.2) :=
    (eventually_all_finite S.finite_toSet).mpr fun a _ =>
      (right_interval h y a.2).and (Mixed.interval h y a.2)
  filter_upwards [hstep,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr hu
  have hp := hu.1
  have hq := hu.2
  rw [hw _ (show y+r ∈ _ by constructor <;> linarith),
    hw _ (show y ∈ _ by constructor <;> linarith),
    hw _ (show y-r ∈ _ by constructor <;> linarith)]
  constructor
  · exact Finset.sum_congr rfl (fun a ha => (hr a ha).1)
  rw [PieceDelta,he _ (left_mem_Icc.mpr h),he _ (right_mem_Icc.mpr h),
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun a ha => (hr a ha).2)

def traceJump (Λ : Region) (t : Bool) (x y : ℝ) : ℤ :=
  ∑ i, PieceDelta Λ t x y i

theorem trace_jumps (hc : Covers starTile Λ) (t : Bool) (x y : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), bit (Trace Λ t x (y+r)) = bit (Trace Λ t x y) ∧
      bit (Trace Λ t x y) - bit (Trace Λ t x (y-r)) = traceJump Λ t x y := by
  filter_upwards [eventually_all.mpr (piece_jumps hc t x y)] with r hr
  simp only [trace_sum hc,traceJump,← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_congr rfl (fun i _ => (hr i).1), Finset.sum_congr rfl (fun i _ => (hr i).2)⟩

theorem trace_as_edges (Λ : Region) (t : Bool) (x y : ℝ) :
    traceJump Λ t x y =
      ∑ n : Col t, (jump Λ (x,y) (t,n.val,false) + jump Λ (x,y) (t,n.val,true)) := by
  classical
  rw [traceJump,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_bool]
  simp only [PieceDelta,bit,jump,posEnd,negEnd,topY,bottom,Prod.mk_sub_mk,
    Bool.false_eq_true,if_false,if_true,add_assoc]
  abel

end PlanarTiling.Splice
