import PlanarTiling.SequenceProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! On a fixed finite-dimensional subspace, scalar tests recover
coefficient estimates. On a subspace of a dual, it suffices to test
against the original vectors. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {x y : ℕ → V} {p q : SeqR}

theorem ctrl_finite [FiniteDimensional ℂ V] (h : ∀ f : V →ₗ[ℂ] ℂ,
    (fun n => f (x n)) =O[L] p) : Ctrl p x := by
  let b := Module.finBasis ℂ V
  have ht := sumCtrl (p := p) (u := fun i n => b.repr (x n) i • b i)
    Finset.univ (fun i _ => single (b i) (h (b.coord i)))
  simpa only [b.sum_repr] using ht

theorem ctrl_test {E : Submodule ℂ V} [FiniteDimensional ℂ E] (he : ∀ n, x n ∈ E)
    (h : ∀ f : V →ₗ[ℂ] ℂ, (fun n => f (x n)) =O[L] p) : Ctrl p x := by
  let u : ℕ → E := fun n => ⟨x n,he n⟩
  have hu : Ctrl p u := by
    apply ctrl_finite
    intro f
    obtain ⟨g,hg⟩ := f.exists_extend
    rw [← hg]
    exact h g
  exact hu.map E.subtype

theorem ctrl_from_bounded (hx : Ctrl 1 x) (h : ∀ f : V →ₗ[ℂ] ℂ,
    (fun n => f (x n)) =O[L] p) : Ctrl p x := by
  obtain ⟨_,_,he⟩ := hx.range
  exact ctrl_test he h

theorem eval_onto (E : Submodule ℂ (Module.Dual ℂ W)) [FiniteDimensional ℂ E]
    (f : E →ₗ[ℂ] ℂ) : ∃ w : W, ∀ v : E, f v = v.val w := by
  let A : W →ₗ[ℂ] Module.Dual ℂ E := E.subtype.dualMap.comp (Module.Dual.eval ℂ W)
  suffices f ∈ LinearMap.range A by
    obtain ⟨w,rfl⟩ := this
    exact ⟨w,fun _ => rfl⟩
  by_contra hn
  obtain ⟨g,hg,hf⟩ := LinearMap.exists_extend_of_notMem
    (0 : LinearMap.range A →ₗ[ℂ] ℂ) hn 1
  obtain ⟨u,rfl⟩ := (Module.evalEquiv ℂ E).surjective g
  have hu : u = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact LinearMap.congr_fun hg ⟨A w,LinearMap.mem_range_self _ _⟩
  rw [hu,map_zero,LinearMap.zero_apply] at hf
  exact zero_ne_one hf

theorem ctrl_dual {T : ℕ → Module.Dual ℂ W}
    (hb : Ctrl 1 T) (h : ∀ w, (fun n => T n w) =O[L] p) : Ctrl p T := by
  obtain ⟨E,hE,he⟩ := hb.range
  let u : ℕ → E := fun n => ⟨T n,he n⟩
  have hu : Ctrl p u := by
    apply ctrl_finite
    intro f
    obtain ⟨w,hw⟩ := eval_onto E f
    simp_rw [hw]
    exact h w
  exact hu.map E.subtype

end PlanarTiling.Flat
