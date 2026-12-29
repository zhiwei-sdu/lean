import PlanarTiling.Plane
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth compactly supported test functions on an open subset of
the plane, represented by their extensions by zero to the whole plane. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}

abbrev Scalar := Plane → ℂ
def Smooth (f : Scalar) := ContDiff ℝ ∞ f
def On (K : Region) (f : Scalar) := Smooth f ∧ support f ⊆ K

theorem Smooth.diff (hf : Smooth f) : Differentiable ℝ f :=
  ContDiff.differentiable hf (by simp)

theorem On.zero (K : Region) : On K 0 :=
  ⟨contDiff_const,by rw [support_zero]; exact empty_subset _⟩

theorem On.mono (hf : On K f) (hk : K ⊆ H) : On H f := ⟨hf.1,hf.2.trans hk⟩

theorem On.add (hf : On K f) (hg : On K g) : On K (f+g) := by
  refine ⟨ContDiff.add hf.1 hg.1,?_⟩
  exact (support_add f g).trans (union_subset hf.2 hg.2)

theorem On.sub (hf : On K f) (hg : On K g) : On K (f-g) := by
  refine ⟨ContDiff.sub hf.1 hg.1,?_⟩
  intro x hx
  by_contra hn
  exact hx (by rw [Pi.sub_apply,notMem_support.mp (mt (@hf.2 x) hn),
    notMem_support.mp (mt (@hg.2 x) hn),sub_zero])

theorem On.scale (hf : On K f) (a : ℂ) : On K (a • f) := by
  refine ⟨ContDiff.const_smul a hf.1,?_⟩
  intro x hx
  exact hf.2 (fun he => hx (by rw [Pi.smul_apply,he,smul_zero]))

def tests (U : Region) : Submodule ℂ Scalar where
  carrier := {φ | ∃ K, IsCompact K ∧ K ⊆ U ∧ On K φ}
  zero_mem' := ⟨∅,isCompact_empty,empty_subset _,On.zero _⟩
  add_mem' := by
    rintro f g ⟨K,hK,hU,hf⟩ ⟨H,hH,hV,hg⟩
    exact ⟨K ∪ H,hK.union hH,union_subset hU hV,(hf.mono subset_union_left).add
      (hg.mono subset_union_right)⟩
  smul_mem' := by
    rintro c f ⟨K,hK,hU,hf⟩
    exact ⟨K,hK,hU,hf.scale c⟩

abbrev Dual (U : Region) := (tests U) →ₗ[ℂ] ℂ

theorem test_smooth (φ : tests U) : Smooth φ.val := by
  obtain ⟨_,_,_,hf⟩ := φ.property
  exact hf.1

def partialD (v : Plane) (f : Scalar) (x : Plane) := fderiv ℝ f x v

theorem Smooth.deriv (hf : Smooth f) (v : Plane) : Smooth (partialD v f) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ f) := ContDiff.fderiv_right hf (by simp)
  exact hh.clm_apply contDiff_const

theorem On.deriv (hf : On K f) (hk : IsCompact K) (v : Plane) : On K (partialD v f) := by
  refine ⟨hf.1.deriv v,?_⟩
  intro x hx
  have he : x ∈ support (fderiv ℝ f) := fun hz => hx (by simp only [partialD,hz,
    ContinuousLinearMap.zero_apply])
  exact closure_minimal hf.2 hk.isClosed (tsupport_fderiv_subset ℝ (subset_closure he))

theorem derivative_test (φ : tests U) (v : Plane) : partialD v φ.val ∈ tests U := by
  obtain ⟨K,hK,hU,hf⟩ := φ.property
  exact ⟨K,hK,hU,hf.deriv hK v⟩

def testD (U : Region) (v : Plane) : Module.End ℂ (tests U) where
  toFun φ := ⟨partialD v φ.val,derivative_test φ v⟩
  map_add' := by
    intro φ ψ
    apply Subtype.ext
    funext x
    change fderiv ℝ (φ.val+ψ.val) x v = _
    rw [fderiv_add ((test_smooth φ).diff x) ((test_smooth ψ).diff x)]
    rfl
  map_smul' := by
    intro c φ
    apply Subtype.ext
    funext x
    change fderiv ℝ (c • φ.val) x v = _
    rw [fderiv_const_smul ((test_smooth φ).diff x) c]
    rfl

def derivative (U : Region) (v : Plane) : Module.End ℂ (Dual U) :=
  -(testD U v).dualMap

theorem derivative_apply (T : Dual U) (v : Plane) (φ : tests U) :
    derivative U v T φ = -T (testD U v φ) := rfl

end PlanarTiling.Distribution
