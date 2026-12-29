import PlanarTiling.WeightedSections

/-! Projecting the almost-everywhere planar tiling equation gives a
one-dimensional equation with positive weights on exactly the
recurrent projection. All sums at fixed abscissa are finite. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {I : Type*} {U V W : Set ℝ}

theorem footprint_kernel (ha : Admissible Ω) (hm : MeasurableSet Ω) :
    ∃ R, LinearWindow.Kernel (lengthAt Ω) R := by
  obtain ⟨R,hR,h⟩ := (foot_bounded ha).subset_ball_lt 0 0
  exact ⟨R,hR,(fun _ hx => h (by_contra fun hn => hx (length_off hn))),
    (frequently_ae_iff.mpr (foot_pos hm ha).ne').mono fun _ hx => (length_pos ha hx).ne'⟩

theorem column_equation {s : Finset ℝ}
    (hs : ∀ a ∈ Project.cols A, x-a ∈ Project.cols Ω → a ∈ s)
    (he : ∃! p, p ∈ A ∧ (x,y)-p ∈ Ω) :
    ∑ a ∈ s, LinearWindow.sum (light (levels Ω (x-a))) (light (levels A a)) y = 1 := by
  classical
  obtain ⟨⟨b,z⟩,⟨hb,hz⟩,hu⟩ := he
  have h₀ (a t : ℝ) (ha : a ≠ b ∨ t ≠ z) :
      light (levels A a) t * light (levels Ω (x-a)) (y-t) = 0 := by
    by_cases ht : t ∈ levels A a
    · have hx : y-t ∉ levels Ω (x-a) := by
        intro h
        have h' := hu (a,t) ⟨ht,h⟩
        exact ha.elim (fun h => h (congrArg Prod.fst h')) (fun h => h (congrArg Prod.snd h'))
      rw [light_off hx,mul_zero]
    rw [light_off ht,zero_mul]
  rw [Finset.sum_eq_single_of_mem b (hs b ⟨_,hb,rfl⟩ ⟨_,hz,rfl⟩)]
  · rw [LinearWindow.sum,finsum_eq_single _ z,
      light_on (show z ∈ levels A b from hb),
      light_on (show y-z ∈ levels Ω (x-b) from hz),one_mul]
    exact fun t hn => h₀ b t (Or.inr hn)
  exact fun a _ hn => finsum_eq_zero_of_forall_eq_zero (fun t => h₀ a t (Or.inl hn))

theorem rate_equation (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hr : Recurrent A) :
    LinearWindow.Constant (lengthAt Ω) (rate (realOf (lamp A))) 1 := by
  classical
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) hc.2] with x hx
  have hb : Bornology.IsBounded (Project.cols Ω) :=
    (ha.1.isCompact_closure.image continuous_fst).isBounded.subset (image_mono subset_closure)
  let F := hr.1 ({x}-Project.cols Ω) ((finite_singleton x).isBounded.sub hb)
  have hs (a) (ha : a ∈ Project.cols A) (hz : x-a ∈ Project.cols Ω) : a ∈ F.toFinset :=
    F.mem_toFinset.mpr ⟨ha,x,mem_singleton _,x-a,hz,sub_sub_cancel _ _⟩
  have he : support (fun a => rate (realOf (lamp A)) a * lengthAt Ω (x-a)) ⊆
      ↑F.toFinset := by
    intro a h
    have h' : a ∈ support (rate (realOf (lamp A))) := left_ne_zero_of_mul h
    rw [rate_support ha hc hr] at h'
    exact hs _ h' (foot_subset _ (by_contra fun hn => right_ne_zero_of_mul h (length_off hn)))
  have ht (a) : Tame (light (levels A a)) := real_lamp A a ▸ (tame_cover ha hc).row a
  rw [LinearWindow.sum,finsum_eq_sum_of_support_subset _ he]
  simp only [rate,real_lamp]
  exact section_rates F.toFinset (fun a => levels Ω (x-a)) (fun a => light (levels A a))
    (fun _ _ => level_meas hm _) (fun _ _ => level_bounded ha _) (fun a _ => ht a)
    (hx.mono fun _ hy => column_equation hs hy)

end PlanarTiling.LineMass
