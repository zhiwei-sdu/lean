import PlanarTiling.PeriodicRegion

/-! Lemma 12.1 with almost everywhere periodicity of the target.
No assumption on the exceptional set under other translations is needed. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Function Shift Filter

theorem exact_periodic_target {T : ℝ} {U : Set ℝ}
    (h : ∀ᵐ x ∂volume, x ∈ U ↔ x + T ∈ U) :
    ∃ V : Set ℝ, (∀ x, x ∈ V ↔ x + T ∈ V) ∧
      ∀ᵐ p : Plane ∂volume, lamp (strip U) p = lamp (strip V) p := by
  let V := {x : ℝ | ∀ n : ℤ, x + n • T ∈ U}
  have he (x : ℝ) (n : ℤ) : x + T + n • T = x + (n+1) • T := by
    rw [add_zsmul,one_zsmul]
    abel
  refine ⟨V,fun x => ?_,?_⟩
  · change (∀ n : ℤ, x + n • T ∈ U) ↔ ∀ n : ℤ, x + T + n • T ∈ U
    constructor
    · intro hx n
      rw [he]
      exact hx _
    intro hx n
    simpa only [he,sub_add_cancel] using hx (n-1)
  have hall : ∀ᵐ x ∂volume, ∀ n : ℤ, x + n • T ∈ U ↔ x + (n+1) • T ∈ U := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [(measurePreserving_add_right volume (n • T)).quasiMeasurePreserving.ae h]
      with x hx
    simpa only [add_zsmul,one_zsmul,add_assoc] using hx
  have hm : ∀ᵐ x ∂volume, x ∈ U ↔ x ∈ V := by
    filter_upwards [hall] with x hx
    constructor
    · intro hu n
      induction n using Int.induction_on with
      | zero => simpa
      | succ m ih => exact (hx _).mp ih
      | pred m ih => exact (hx _).mpr (by simpa using ih)
    intro hv
    simpa using hv 0
  have hp : Measure.QuasiMeasurePreserving Prod.fst (volume : Measure Plane) volume :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hp.ae hm] with p heq
  by_cases hπ : p.1 ∈ U
  · simp [lamp,strip,hπ,heq.mp hπ]
  simp [lamp,strip,hπ,mt heq.mpr hπ]

theorem lemma121_ae {Ω A : Region} {U : Set ℝ} {T : ℝ}
    (ha : Admissible Ω) (hd : DenseSites A) (hl : FLC A) (ht : 0 < T)
    (hr : finiteAbscissae A T) (hu : ∀ᵐ x ∂volume, x ∈ U ↔ x+T ∈ U)
    (he : ∀ᵐ x ∂volume, conv (lamp Ω) (lamp A) x = lamp (strip U) x) :
    ∃ A' : Region, A'.Countable ∧ LocFinite A' ∧
      (∀ᵐ x ∂volume, conv (lamp Ω) (lamp A') x = lamp (strip U) x) ∧
      ∃ t : ℝ, 0 < t ∧ Period A' (0,t) ∧
      ∃ n : ℕ, 0 < n ∧ 0 < (n:ℝ)*T ∧ ∃ s : ℝ, Period A' ((n:ℝ)*T,s) := by
  obtain ⟨V,hv,hm⟩ := exact_periodic_target hu
  obtain ⟨B,hb,hlb,he',hp⟩ := lemma121 ha hd hl ht hr hv (he.and hm |>.mono
    fun _ h => h.1.trans h.2)
  exact ⟨B,hb,hlb,(he'.and hm).mono fun _ h => h.1.trans h.2.symm,hp⟩

end PlanarTiling
