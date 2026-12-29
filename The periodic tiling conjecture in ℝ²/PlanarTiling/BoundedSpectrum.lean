import PlanarTiling.PowerMode
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The spectrum of any finite-dimensional translation-stable space of
bounded signals. One finite set of frequencies works for the entire space. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}
open Module
variable {L M : ℝ}
variable {V : Submodule ℂ Signal} {T : End ℂ V}

def Acts (T : End ℂ V) (t : ℝ) := ∀ (w : V) x, (T w).val x = w.val (x+t)

theorem simple_kernel (ht : Acts T t) (hb : ∀ w : V, Controlled w.val)
    (w : V) (c : ℂ) (h : (T - c • (1 : End ℂ V)) ((T - c • (1 : End ℂ V)) w) = 0) :
    (T - c • (1 : End ℂ V)) w = 0 := by
  let v := (T - c • (1 : End ℂ V)) w
  have he : T v = c • v := sub_eq_zero.mp h
  have hmode : Mode v.val t c := by
    intro x
    rw [← ht v x,he]
    rfl
  have hstep (x : ℝ) : w.val (x+t) = c*w.val x + v.val x := by
    rw [← ht w x]
    change (T w).val x = _ + ((T w).val x - c*w.val x)
    abel
  exact Subtype.ext (no_chain (hb w) (hb v) hmode hstep)

theorem general_is_simple (ht : Acts T t) (hb : ∀ w : V, Controlled w.val)
    {w : V} (h : w ∈ T.maxGenEigenspace c) : w ∈ T.eigenspace c := by
  obtain ⟨k,hk⟩ := (T.mem_maxGenEigenspace c w).mp h
  clear h
  let U := T - c • (1 : End ℂ V)
  have hu : U w = 0 := by
    change (U^k) w = 0 at hk
    induction k generalizing w with
    | zero =>
      rw [pow_zero,End.one_apply] at hk
      rw [hk,map_zero]
    | succ n ih =>
      rw [pow_succ,End.mul_apply] at hk
      exact simple_kernel ht hb w c (ih hk)
  exact End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hu)

theorem mode_of_eigen (ht : Acts T t) {w : V} (h : w ∈ T.eigenspace c) :
    Mode w.val t c := by
  intro x
  rw [← ht w x,End.mem_eigenspace_iff.mp h]
  rfl

theorem spectrum_finite [FiniteDimensional ℂ V] (T : End ℂ V) :
    {z | T.HasEigenvalue z}.Finite := by
  let S := {z | T.HasEigenvalue z}
  choose w hw using fun z : ↥S => End.HasEigenvalue.exists_hasEigenvector
    (show T.HasEigenvalue z.val from z.property)
  exact finite_coe_iff.mp (T.eigenvectors_linearIndependent S w hw).finite

theorem unit_spectrum (ht : Acts T t) (hb : ∀ w : V, Controlled w.val)
    (h : T.HasEigenvalue c) : ‖c‖ = 1 := by
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  exact (mode_of_eigen ht hv.1).norm_one (fun he => hv.2 (Subtype.ext he)) (hb v)

theorem split_spectrum [FiniteDimensional ℂ V] (ht : Acts T t)
    (hb : ∀ w : V, Controlled w.val) (E : Finset ℂ) (hE : ∀ z, z ∈ E ↔ T.HasEigenvalue z)
    (w : V) : ∃ v : ℂ → V, (∀ z, v z ∈ T.eigenspace z) ∧ (∑ z ∈ E, v z) = w := by
  classical
  have hw : w ∈ ⨆ z, T.maxGenEigenspace z := by rw [T.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun a => ∃ v : ℂ → V,
    (∀ z, v z ∈ T.eigenspace z) ∧ (∑ z ∈ E, v z) = a) hw ?_ ?_ ?_
  · intro z v hv
    have h := general_is_simple ht hb hv
    by_cases hn : v = 0
    · exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp [hn]⟩
    have hz := (hE z).mpr (End.hasEigenvalue_of_hasEigenvector ⟨h,hn⟩)
    refine ⟨fun u => if u = z then v else 0,fun u => ?_,by simp [hz]⟩
    by_cases hu : u = z
    · subst u; simpa using h
    simp [hu]
  · exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩
  · intro a b ha hb
    obtain ⟨f,hf,ef⟩ := ha
    obtain ⟨g,hg,eg⟩ := hb
    exact ⟨fun z => f z + g z,fun z => Submodule.add_mem _ (hf z) (hg z),
      by rw [Finset.sum_add_distrib,ef,eg]⟩

end PlanarTiling.Frequency
