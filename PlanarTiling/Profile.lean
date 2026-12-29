import PlanarTiling.Mobile

/-! A globally invariant colour admits a Borel transverse profile.
Fubini is used twice. The null set may depend on the translation. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

theorem invariant_profile {f : Config} (hd : d ≠ 0)
    (hm : Measurable f) (hb : Binary f)
    (h : ∀ z, det d z = 0 → ∀ᵐ x ∂volume, f x = f (x+z)) :
    ∃ g : ℝ → ℤ, Measurable g ∧ (∀ t, g t = 0 ∨ g t = 1) ∧
      ∀ᵐ x ∂volume, f x = g (det d x) := by
  have he : ∀ᵐ x ∂volume, ∀ᵐ a : ℝ ∂volume, f x = f (x+a • d) := by
    have hm' : MeasurableSet {z : ℝ × Plane | f z.2 = f (z.2+z.1 • d)} :=
      measurableSet_eq_fun (hm.comp measurable_snd)
        (hm.comp (measurable_snd.add (measurable_fst.smul measurable_const)))
    exact (Measure.ae_ae_comm hm').mp
      (Eventually.of_forall fun a => h _ (by rw [det_smul,det_self,mul_zero]))
  have he' : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, f x = f (sample 0 d (det d x) y) := by
    have hm' : MeasurableSet {z : Plane × ℝ | f z.1 = f (sample 0 d (det d z.1) z.2)} :=
      measurableSet_eq_fun (hm.comp measurable_fst)
        (hm.comp ((sample_cont 0 d).measurable.comp
          (((continuous_det d).measurable.comp measurable_fst).prodMk measurable_snd)))
    apply (Measure.ae_ae_comm hm').mp
    filter_upwards [he] with x hx
    filter_upwards [(measurePreserving_sub_right (μ := volume) (along 0 d x)).quasiMeasurePreserving.ae hx]
      with y hy
    have eq := sample_eq hd 0 x y
    rw [sub_zero] at eq
    rwa [eq]
  obtain ⟨y,hy⟩ := he'.exists
  exact ⟨fun t => f (sample 0 d t y),hm.comp ((sample_cont 0 d).measurable.comp
    (measurable_id.prodMk measurable_const)),fun t => hb _,hy⟩

theorem profiles [Countable K] (hd : d ≠ 0) (hm : ∀ k, Measurable (F k))
    (hb : ∀ k, Binary (F k)) (hs : ∀ p, Straight p d F) :
    ∃ G : K → ℝ → ℤ, (∀ k, Measurable (G k)) ∧
      (∀ k t, (G k t).natAbs ≤ 1) ∧ ∀ᵐ x ∂volume, ∀ k, F k x = G k (det d x) := by
  choose G hG hB hE using fun k => invariant_profile hd (hm k) (hb k)
    (fun _ hz => (slide_all hs hz).mono fun _ hx => hx k)
  refine ⟨G,hG,?_,ae_all_iff.mpr hE⟩
  intro k t
  rcases hB k t with h|h <;> rw [h] <;> decide

end PlanarTiling.Ray
