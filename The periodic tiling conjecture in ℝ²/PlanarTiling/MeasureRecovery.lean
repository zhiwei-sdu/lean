import PlanarTiling.LocalVariation

/-! Recover the topological support of the original measure when the
support of its signed difference, tested locally on bounded Borel sets,
has finite local complexity. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory LineMass Average Metric
open scoped Pointwise
variable {a b h x : ℝ} {P D : Set ℝ} {u v : ℝ → ℝ} {n : ℕ}
variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
open Project

def signedSupport (ν : Set ℝ → ℝ) : Set ℝ :=
  {x | ∀ U ∈ 𝓝 x, ∃ S ⊆ U, MeasurableSet S ∧ Bornology.IsBounded S ∧ ν S ≠ 0}

theorem total_single (u : ℝ → ℝ) (x : ℝ) : total u {x} = u x := by
  unfold total
  rw [finsum_eq_single _ x,light_on (mem_singleton _),mul_one]
  exact fun y hy => by rw [light_off (mt mem_singleton_iff.mp hy),mul_zero]

theorem signed_support_eq {ν : Set ℝ → ℝ} (hl : LocFinite (support u))
    (he : ∀ S, Bornology.IsBounded S → MeasurableSet S → ν S = total u S) :
    signedSupport ν = support u := by
  ext x
  constructor
  · intro hx
    by_contra hn
    let A := support u ∩ ball x 1
    have ha : A.Finite := hl _ isBounded_ball
    have ho : ball x 1 ∩ Aᶜ ∈ 𝓝 x :=
      inter_mem (ball_mem_nhds _ zero_lt_one)
        (ha.isClosed.isOpen_compl.mem_nhds (fun h => hn h.1))
    obtain ⟨S,hs,hm,hb,hne⟩ := hx _ ho
    apply hne
    rw [he _ hb hm,total]
    apply finsum_eq_zero_of_forall_eq_zero
    intro y
    by_cases hy : y ∈ S
    · have hz : y ∉ support u := fun h => (hs hy).2 ⟨h,(hs hy).1⟩
      rw [notMem_support.mp hz,zero_mul]
    rw [light_off hy,mul_zero]
  intro hx U hU
  have hb := (finite_singleton x).isBounded
  have hm := measurableSet_singleton x
  exact ⟨{x},singleton_subset_iff.mpr (mem_of_mem_nhds hU),hm,hb,
    ((he _ hb hm).trans (total_single _ _)).trans_ne hx⟩

theorem support_signedDiff (hl : LocFinite μ.support) (ht : massBound μ) (b : ℝ) (n : ℕ) :
    signedSupport (signedDiff μ b n) = support (diff b n (atom μ)) :=
  signed_support_eq (diff_tame (atom_tame hl ht) b n).1
    (fun _ hs hm => signedDiff_eq hl ht hs hm b n)

theorem lemma103_integral (hm : NullMeasurableSet P volume) (hs : Bornology.IsBounded P)
    (hp : 0 < volume P) (hl : LocFinite μ.support) (ht : massBound μ)
    (he : ∀ᵐ x ∂volume, (∫ y, light P (x-y) ∂μ) = 1)
    (hb : 0 < b) (hr : ∃ q : ℚ, b / volume.real P = (q:ℝ)) (hk : 0 < n)
    (hf : FLC (signedSupport (signedDiff μ b n))) :
    ∃ D : Set ℝ, D.Finite ∧ OnGrid μ.support D b := by
  rw [support_signedDiff hl ht] at hf
  exact lemma103_measure hm hs hp hl ht he hb hr hk hf

end PlanarTiling.Frequency
