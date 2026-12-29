import PlanarTiling.ComplexUnique
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A finite observation window separates all bounded convolution solutions
on a prescribed locally finite set. The value of the constant is unrestricted. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}
open Module
abbrev Signal := ℝ → ℂ

def Controlled (w : Signal) : Prop := ∃ M : ℝ, ∀ x, ‖w x‖ ≤ M

theorem Controlled.add (h : Controlled w) (h' : Controlled v) : Controlled (w+v) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := h'
  exact ⟨A+B,fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

theorem Controlled.scale (h : Controlled w) (c : ℂ) : Controlled (c • w) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨‖c‖*A,fun x => ?_⟩
  rw [Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)

theorem Constant.add (h : Constant g w c) (h' : Constant g v u)
    (hb : Bornology.IsBounded (support g)) (hw : LocFinite (support w))
    (hv : LocFinite (support v)) : Constant g (w+v) (c+u) := by
  filter_upwards [h,h'] with x hx hy
  simp only [sum,Pi.add_apply,add_mul]
  rw [finsum_add_distrib (finite_sum hb hw x) (finite_sum hb hv x)]
  exact congrArg₂ (·+·) hx hy

theorem Constant.scale (h : Constant g w c) (a : ℂ) : Constant g (a • w) (a*c) := by
  filter_upwards [h] with x hx
  rw [← hx]
  simp only [sum,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_finsum]

def solutions (hg : Kernel g R) (hd : LocFinite D) : Submodule ℂ Signal where
  carrier := {w | support w ⊆ D ∧ Controlled w ∧ ∃ c : ℂ, Constant g w c}
  zero_mem' := by
    refine ⟨by simp,⟨0,by simp⟩,0,Eventually.of_forall fun x => ?_⟩
    simp [sum]
  add_mem' := by
    rintro w v ⟨hw,bw,c,hc⟩ ⟨hv,bv,d,he⟩
    refine ⟨?_,bw.add bv,c+d,hc.add he hg.bdd (hd.mono hw) (hd.mono hv)⟩
    intro x hx
    by_contra hn
    apply hx
    rw [Pi.add_apply,notMem_support.mp (mt (@hw x) hn),
      notMem_support.mp (mt (@hv x) hn),add_zero]
  smul_mem' := by
    rintro a w ⟨hw,bw,c,hc⟩
    refine ⟨?_,bw.scale a,a*c,hc.scale a⟩
    intro x hx
    exact hw (fun h => hx (by rw [Pi.smul_apply,h,smul_zero]))

theorem mem_solutions (hg : Kernel g R) (hd : LocFinite D) :
    w ∈ solutions hg hd ↔ support w ⊆ D ∧ Controlled w ∧ ∃ c : ℂ, Constant g w c := Iff.rfl

theorem finite_solutions (hg : Kernel g R) (hd : LocFinite D) :
    FiniteDimensional ℂ ↥(solutions hg hd) := by
  let I := D ∩ Icc (-2*R) (2*R)
  have hi : I.Finite := hd _ isCompact_Icc.isBounded
  letI := hi.fintype
  let F : ↥(solutions hg hd) →ₗ[ℂ] (↥I → ℂ) := {
    toFun := fun w i => w.val i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective F
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  apply Subtype.ext
  change w.val = 0
  by_contra hn
  obtain ⟨hs,_,_,he⟩ := (mem_solutions hg hd).mp w.property
  obtain ⟨x,hx,hx'⟩ := no_hole hg (hd.mono hs) he hn 0
  rw [sub_zero,abs_le] at hx'
  let i : ↥I := ⟨x,hs hx,by linarith,hx'.2⟩
  exact hx (congrFun hw i)

end PlanarTiling.Frequency
