import PlanarTiling.DirectionFactors
import PlanarTiling.MarkedProduct

/-! The second branch yields a horizontal local image condition
after a possibly empty product of nonvertical differences. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise
variable {D : Set ℝ} {X : Type} {C : X → Region} {u : Ultrafilter X} {l : Filter X}
  {m : X → ↥A → Plane} {f : Plane → K} {g : X → Plane → K}
variable {n : ℕ} {w : Plane → Fin n}
open Shift
variable {k : K} {r s : X → Plane} {P : Pol}
variable {e : Change} {t : ℝ}
variable {G : Type} [AddCommGroup G] {π : Plane →+ G}

def InitialProduct (A : Region) : Prop :=
  ∃ (s : Finset Plane) (v : Plane → Plane), (∀ i ∈ s, (v i).1 ≠ 0) ∧
    LocalImages horizontal (support (Shift.piece (lamp A) s v)) ∧
    ProductZero (Shift.piece (lamp A) s v)

theorem single_product (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hn : NoTwo Ω) (hc : Covers Ω A) : InitialProduct A := by
  obtain ⟨s,v,hv,h⟩ := direction_factors ha hm
  obtain ⟨t,ht⟩ := column_period ha hm
  have hl : LocFinite (support (lamp A)) := by rw [lamp_support]; exact hc.locFinite ha
  have hh : Solves Ω (lamp A) 1 := conv_one hc
  have hp : ((0,t) : Plane) ≠ 0 := fun he => ht.1.ne' (congrArg Prod.snd he)
  refine ⟨s,v,hv,h.images ha hm hn hc,product_after_delta ha (local_piece hl _ _)
    ((lamp_binary _).limited.piece s v) (hh.piece ha hl s v) hp ?_ ?_⟩
  · rw [Shift.piece,act_swap,show act (delta ((0,t) : Plane)) (1 : Config) = 0 from
      funext fun x => by rw [delta_apply,Pi.one_apply,Pi.one_apply,sub_self,Pi.zero_apply],
      act_vanish]
  rw [Shift.piece,act_product]
  exact ((h.with_vertical ht).images ha hm hn hc).flc

theorem initial_of_flc (hl : FLC (cols A)) (h : ProductZero (lamp A)) :
    InitialProduct A := by
  refine ⟨∅,id,by simp,?_⟩
  rw [piece_empty,lamp_support]
  refine ⟨?_,h⟩
  intro W hw
  apply (hl (Prod.fst '' closure W)
    (hw.isCompact_closure.image continuous_fst).isBounded).subset
  rintro _ ⟨_,⟨⟨p,hp,q,hq,rfl⟩,hw'⟩,rfl⟩
  exact ⟨sub_mem_sub ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩,_,subset_closure hw',rfl⟩

end PlanarTiling.Project
