import PlanarTiling.PositiveExpansion
import PlanarTiling.LabelLimit
import PlanarTiling.ConstantBall

/-! Two incommensurable essential periods force constancy for
a measurable function with a countable range. The exceptional
sets are allowed to depend on the two periods. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}
variable {u : ℝ → ℝ → ℝ} {U : Set ℝ}

def aePeriods (g : ℝ → ℝ) : AddSubgroup ℝ where
  carrier := {t | ∀ᵐ x ∂volume, g x = g (x+t)}
  zero_mem' := by simpa only [mem_setOf_eq,add_zero] using
    (Eventually.of_forall (f := ae (volume : Measure ℝ)) fun x => (rfl : g x = g x))
  add_mem' := by
    intro a b ha hb
    simp only [mem_setOf_eq] at ha hb ⊢
    filter_upwards [ha,(measurePreserving_add_right volume a).quasiMeasurePreserving.ae hb]
      with x hx hy
    rw [← add_assoc]
    exact hx.trans hy
  neg_mem' := by
    intro a ha
    simp only [mem_setOf_eq] at ha ⊢
    filter_upwards [(measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae ha]
      with x hx
    rw [neg_add_cancel_right] at hx
    exact hx.symm

theorem dense_periods (H : AddSubgroup ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ¬ Related a b) (h₁ : a ∈ H) (h₂ : b ∈ H) : Dense (H : Set ℝ) := by
  rcases H.dense_or_cyclic with hd|⟨t,ht⟩
  · exact hd
  rw [← AddSubgroup.zmultiples_eq_closure] at ht
  rw [ht,AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m,hm⟩ := h₁
  obtain ⟨n,hn⟩ := h₂
  refine (h ⟨n,m,fun h => hb (by rw [← hn,h,zero_smul]),
    fun h => ha (by rw [← hm,h,zero_smul]),?_⟩).elim
  rw [← hm,← hn,← zsmul_eq_mul,← zsmul_eq_mul,smul_comm]

theorem binary_dense {H : AddSubgroup ℝ} (hd : Dense (H : Set ℝ))
    {f : ℝ → ℤ} (hm : Measurable f) (hf : (range f).Finite)
    (h : ∀ t ∈ H, ∀ᵐ x ∂volume, f x = f (x+t)) (t : ℝ) :
    ∀ᵐ x ∂volume, f x = f (x+t) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (hd t)
  have hu : Tendsto (fun n => z n - t) atTop (𝓝 0) := by
    simpa only [sub_self] using ht.sub_const t
  let F := fun _ : Unit => fun x => f (x+t)
  have hF : Measurable (F ()) := hm.comp (measurable_id.add_const t)
  have hv : (range (F ())).Finite := hf.subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
  have hh (N : ℕ) : ∀ᵐ x ∂volume, x ∈ closedBall (0:ℝ) N → f x = f (x+t) := by
    refine label_limit (F := F) (v := fun _ n => z n-t)
      (measurePreserving_sub_right volume) isClosed_closedBall.measurableSet
      isBounded_closedBall.measure_lt_top.ne (fun _ => hF) (fun _ => hv)
      (fun _ => hu) (fun x w => f x = w ()) ?_
    apply Eventually.of_forall
    intro n
    filter_upwards [h _ (hz n)] with x hx _
    simpa only [F,add_assoc,sub_add_cancel] using hx
  filter_upwards [ae_all_iff.mpr hh] with x hx
  obtain ⟨N,hN⟩ := exists_nat_gt (dist x 0)
  exact hx N hN.le

end PlanarTiling.LineMass
