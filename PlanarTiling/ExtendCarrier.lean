import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Algebra.Group.Basic

/-! A single continuous extension agreeing with the additive function
on the carriers and their pairwise sums. It need not be globally additive. -/
noncomputable section
namespace PlanarTiling.Carrier
open Set Function Topology
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [T2Space G] [NormalSpace G] {K L : Set G} {f : G →+ ℝ}

theorem extend_sum (hk : IsCompact K) (h₀ : (0:G) ∈ K) (hf : ContinuousOn f K) :
    ∃ d : C(G,ℝ), EqOn d f K ∧ ∀ x ∈ K, ∀ y ∈ K, d (x+y) = d x + d y := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let q : ↥K × ↥K → G := fun p => p.1.val + p.2.val
  have hq : Continuous q := by unfold q; fun_prop
  have hQ : IsQuotientMap (rangeFactorization q) :=
    hq.rangeFactorization.isClosedMap.isQuotientMap hq.rangeFactorization rangeFactorization_surjective
  have hc : Continuous ((range q).restrict f) := by
    rw [hQ.continuous_iff]
    have he : (range q).restrict f ∘ rangeFactorization q =
        fun p => K.restrict f p.1 + K.restrict f p.2 := by
      funext p
      exact map_add f _ _
    rw [he]
    exact (hf.restrict.comp continuous_fst).add (hf.restrict.comp continuous_snd)
  obtain ⟨d,hd⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hq).isClosed
    (⟨_,hc⟩ : C(↥(range q),ℝ))
  have he (x : G) (hx : x ∈ K) (y : G) (hy : y ∈ K) : d (x+y) = f (x+y) :=
    DFunLike.congr_fun hd ⟨_,⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩⟩
  have hh : EqOn d f K := fun x hx => by simpa using he x hx 0 h₀
  exact ⟨d,hh,fun x hx y hy => by rw [he x hx y hy,map_add,hh hx,hh hy]⟩

theorem extend_labels (hk : IsCompact K) (hl : IsCompact L)
    (hf : ContinuousOn f K) (hg : ContinuousOn f L) :
    ∃ d : C(G,ℝ), EqOn d f L ∧ ∀ x ∈ K, ∀ y ∈ L, d (x+y) = d x + d y := by
  have hc := hf.union_of_isClosed hg hk.isClosed hl.isClosed
  have hs := hc.union_of_isClosed (continuousOn_singleton _ 0)
    (hk.union hl).isClosed isClosed_singleton
  obtain ⟨d,he,hd⟩ := extend_sum ((hk.union hl).union isCompact_singleton) (Or.inr rfl) hs
  exact ⟨d,(fun _ hy => he (Or.inl (Or.inr hy))),
    fun x hx y hy => hd x (Or.inl (Or.inl hx)) y (Or.inl (Or.inr hy))⟩

end PlanarTiling.Carrier
