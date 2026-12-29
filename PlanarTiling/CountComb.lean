import PlanarTiling.CosetContribution
import PlanarTiling.LateralCount
import PlanarTiling.ConvolutionValues
import PlanarTiling.PeriodicMass

/-! The ordinary indicator comb counts points. Its constant value is
the length of the set divided by one period. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
open Metric
variable {t h R : ℝ} {P D : Set ℝ} {z c : ℂ} {w : Signal} {b : I → ℝ}
open Project LineMass
open scoped Classical

def lift (u : ℝ → ℝ) : Signal := fun x => (u x : ℂ)

theorem lift_light (P : Set ℝ) : lift (light P) = lit P := by
  funext x
  by_cases hx : x ∈ P <;> simp [lift,lit,light,hx]

theorem lift_sum (u v : ℝ → ℝ) (x : ℝ) :
    (LinearWindow.sum u v x : ℂ) = sum (lift u) (lift v) x := by
  have e := AddMonoidHom.map_finsum_of_injective Complex.ofRealHom.toAddMonoidHom
    Complex.ofReal_injective (fun y => v y * u (x-y))
  exact e.trans (finsum_congr fun _ => Complex.ofReal_mul _ _)

theorem lift_constant {u : ℝ → ℝ} {d : ℝ}
    (he : LinearWindow.Constant (light P) u d) :
    Constant (lit P) (lift u) (d:ℂ) := by
  filter_upwards [he] with x hx
  rw [← lift_light,← lift_sum,hx]

theorem line_repeats (h : ℝ) : Repeats (line 0 h) h := by
  intro x
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n+1,by push_cast; ring⟩
  rintro ⟨n,hn⟩
  refine ⟨n-1,?_⟩
  push_cast
  linarith

theorem unit_charge (hh : 0 < h) : charge (light (line 0 h)) 0 h = 1 := by
  have hz : (0:ℝ) ∈ line 0 h := ⟨0,by simp⟩
  have hh' : (0:ℝ) ∈ Ico 0 h := ⟨le_rfl,hh⟩
  unfold charge
  rw [finsum_eq_single _ 0,light_on hz,span_eq hh.le,if_pos hh',one_mul]
  intro x hx
  by_cases ht : x ∈ line 0 h
  · rw [span_eq hh.le,if_neg,mul_zero]
    rintro hu
    obtain ⟨n,rfl⟩ := ht
    have e : n = 0 := (Strip.offset_unique hh 0).unique hu (by simpa)
    exact hx (by simp [e])
  rw [light_off ht,zero_mul]

theorem comb_nat (hb : Bornology.IsBounded P) (hh : h ≠ 0) (x : ℝ) :
    ∃ n : ℕ, comb P h 1 x = (n:ℂ) := by
  obtain ⟨E,hE⟩ := comb_window hb hh (1:ℂ) (finite_singleton x).isBounded
  refine ⟨(E.filter fun n : ℤ => x-n*h ∈ P).card,?_⟩
  rw [hE x (mem_singleton _)]
  simp only [one_zpow,one_mul,lit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem integer_ratio (hm : MeasurableSet P) (hb : Bornology.IsBounded P)
    (hh : 0 < h) (he : ∀ᵐ x ∂volume, comb P h 1 x = c) :
    ∃ n : ℕ, volume.real P / h = (n:ℝ) := by
  obtain ⟨x,hx⟩ := he.exists
  obtain ⟨n,hn⟩ := comb_nat hb hh.ne' x
  have hc : c = n := hx.symm.trans hn
  let C := line 0 h
  have hs : LinearWindow.Constant (light P) (light C) (n:ℝ) := by
    filter_upwards [he] with y hy
    apply Complex.ofReal_injective
    rw [lift_sum,lift_light,lift_light,Complex.ofReal_natCast]
    have e : lit C = C.indicator (fun _ => (1:ℂ)) := by
      funext a
      simp [lit,indicator]
    rw [e,mode_line hh.ne' (z := 1) (fun _ => (one_mul _).symm) one_ne_zero,
      sub_zero,one_mul,hy,hc]
  have hw := tame_light ((line_repeats h).flc (line_local 0 hh.ne') hh)
  have eq := constant_rate hm hb hw hs
  rw [density_periodic hw hh (line_repeats h).light_period,unit_charge hh] at eq
  exact ⟨n,by rw [← eq]; ring⟩

end PlanarTiling.Frequency
