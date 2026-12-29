import PlanarTiling.ConvolutionValues

/-! A periodic summand convolves to a constant on its own.
An incommensurable extra difference can be removed: its constant
right side vanishes by the density identity. -/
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

theorem difference_constant (hb : Bornology.IsBounded (support g))
    (hw : Tame w) (h : Constant g w c) (a : ℝ) : Constant g (jump a w) 0 := by
  simpa only [sub_self] using h.sub (h.shift a) hb hw.1 (hw.shift a).1

theorem steps_constant (hb : Bornology.IsBounded (support g))
    (hw : Tame w) (h : Constant g w c) (J : Finset ℝ) :
    ∃ d, Constant g (steps J w) d := by
  induction J using Finset.induction_on with
  | empty => rw [steps_empty]; exact ⟨c,h⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd⟩ := ih
    rw [steps_insert ha]
    exact ⟨0,difference_constant hb (tame_steps hw s) hd _⟩

theorem constant_predecessor (hm : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hw : Tame w) (hp : Periodic w a) (ha : a ≠ 0) (hb' : b ≠ 0) (hn : ¬Related a b)
    (he : Constant (light U) (jump b w) c) : ∃ d, Constant (light U) w d := by
  have hz : c = 0 := by
    rw [← constant_rate hm hb (hw.jump b) he]
    change density (w-(fun z => w (z+b))) * _ = _
    rw [density_sub hw (hw.shift _),hw.density_shift,sub_self,zero_mul]
  have h₁ : Periodic (LinearWindow.sum (light U) w) a := by
    intro x
    rw [← sum_shift,show (fun z => w (z+a)) = w from funext hp]
  have h₂ : ∀ᵐ x ∂volume, LinearWindow.sum (light U) w x =
      LinearWindow.sum (light U) w (x+b) := by
    filter_upwards [he] with x hx
    change LinearWindow.sum (light U) (w-(fun z => w (z+b))) x = c at hx
    rw [sum_sub (by rwa [light_support]) hw.1 (hw.shift b).1,sum_shift,hz,sub_eq_zero] at hx
    exact hx
  obtain ⟨hc,hm'⟩ := convolution_values hw.1 hm hb
  exact two_period_constant hc hm' ha hb' hn h₁ h₂

theorem remove_steps (hm : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hw : Tame w) (hp : Periodic w a) (ha : a ≠ 0)
    (hn : ∀ b ∈ J, b ≠ 0 ∧ ¬Related a b)
    (he : Constant (light U) (steps J w) c) : ∃ d, Constant (light U) w d := by
  induction J using Finset.induction_on generalizing c with
  | empty => rw [steps_empty] at he; exact ⟨c,he⟩
  | @insert b J h ih =>
    obtain ⟨hb',hn'⟩ := hn b (Finset.mem_insert_self _ _)
    have hp' : Periodic (steps J w) a := by
      rw [← jump_period,← steps_comm,jump_period.mpr hp,steps_zero]
    rw [steps_insert h] at he
    obtain ⟨d,hd⟩ := constant_predecessor hm hb (tame_steps hw J) hp' ha hb' hn' he
    exact ih (fun i hi => hn i (Finset.mem_insert_of_mem hi)) hd

theorem Expansion.individual (h : Expansion J w u) (hJ : Reduced J)
    (hw : Tame w) (hm : MeasurableSet U) (hb : Bornology.IsBounded U)
    (he : Constant (light U) w c) (ha : a ∈ J) :
    ∃ d, Constant (light U) (u a) d := by
  obtain ⟨d,hd⟩ := steps_constant (by rwa [light_support]) hw he (J.erase a)
  rw [h.2,steps_sum,Finset.sum_eq_single_of_mem a ha (fun b hb hne =>
    steps_period (Finset.mem_erase.mpr ⟨hne,hb⟩) (h.1 b hb).1.period)] at hd
  apply remove_steps hm hb (h.1 a ha).2 (h.1 a ha).1.period (hJ.1 a ha).ne' _ hd
  intro b h'
  obtain ⟨hn,hb'⟩ := Finset.mem_erase.mp h'
  exact ⟨(hJ.1 b hb').ne',fun h => hn (hJ.2 a ha b hb' h).symm⟩

end PlanarTiling.LineMass
