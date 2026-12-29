import PlanarTiling.RationalWeights

/-! Every nonzero nonnegative periodic summand tiling a common
indicator has period commensurable with the measure of that set. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}
variable {u : ℝ → ℝ → ℝ} {U : Set ℝ}
open LinearWindow

theorem constant_positive (hb : Bornology.IsBounded U) (hu : 0 < volume U)
    (hw : Tame w) (hn : ∀ x, 0 ≤ w x) (hne : w ≠ 0) (h : Constant (light U) w c) :
    0 < c := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
  have hp : 0 < w z := lt_of_le_of_ne (hn z) (Ne.symm hz)
  obtain ⟨x,hx,hx'⟩ := ((frequently_ae_iff.mpr hu.ne').and_eventually
    ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae h)).exists
  rw [← hx',LinearWindow.sum]
  let F := finite_sum (g := light U) (by rwa [light_support]) hw.1 (x+z)
  have he : w z * light U (x+z-z) = w z := by rw [add_sub_cancel_right,light_on hx,mul_one]
  have hi := F.mem_toFinset.mpr (show z ∈ support (fun i => w i * light U (x+z-i))
    from he.trans_ne hp.ne')
  rw [finsum_eq_sum_of_support_subset _ F.coe_toFinset.ge]
  exact lt_of_lt_of_le (he.symm ▸ hp : 0 < w z * light U (x+z-z))
    (Finset.single_le_sum (f := fun i => w i * light U (x+z-i))
      (fun i _ => mul_nonneg (hn i) (light_nonneg _ _)) hi)

theorem rational_multiple {q : ℚ} (ha : a ≠ 0) (he : a = (q:ℝ)*b) : Related a b := by
  have hn : q ≠ 0 := fun h => ha (by rw [he,h,Rat.cast_zero,zero_mul])
  refine ⟨q.den,q.num,by exact_mod_cast q.den_ne_zero,Rat.num_ne_zero.mpr hn,?_⟩
  rw [Int.cast_natCast,he,Rat.cast_def,← mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

theorem period_ratio_real (hm : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hw : Tame w) (ha : 0 < a) (hp : Periodic w a)
    (hc : c ≠ 0) (he : Constant (light U) w c) : Related a (volume.real U) := by
  obtain ⟨r,hr,hq⟩ := normalize_additive hc
  have hv := map_tame r hw (finite_periodic_range hw ha hp)
  have hp' : Periodic (fun x => r (w x)) a := fun x => congrArg r (hp x)
  have h := constant_rate hm hb hv (map_constant r hw hb he)
  obtain ⟨q,hq'⟩ := hq (charge w 0 a)
  rw [hr,density_periodic hv ha hp',map_charge r hw ha,hq',div_mul_eq_mul_div,
    div_eq_iff ha.ne',one_mul] at h
  exact rational_multiple ha.ne' h.symm

theorem Expansion.period_of_indicator (h : Expansion J w u) (hJ : Reduced J)
    (hw : Tame w) (hm : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hu : 0 < volume U) (hn : ∀ z, 0 ≤ w z) (he : Constant (light U) w c) :
    ∃ t : ℝ, 0 < t ∧ Periodic w t := by
  have hh (a) (ha : a ∈ J) (h' : u a ≠ 0) : Related a (volume.real U) := by
    obtain ⟨d,hd⟩ := h.individual hJ hw hm hb he ha
    obtain ⟨hp,ht⟩ := h.1 a ha
    exact period_ratio_real hm hb ht (hJ.1 a ha) hp.period
      (constant_positive hb hu ht (hp.nonneg hn) h' hd).ne' hd
  exact h.one_period hJ fun a ha b hb ha' hb' => (hh a ha ha').trans (hh b hb hb').symm

end PlanarTiling.LineMass
