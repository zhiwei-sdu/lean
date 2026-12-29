import PlanarTiling.LateralCount

/-! Vertical integration of a strip covered by centres on the
graph of a function. The graph need not be horizontal. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
open LinearWindow LineMass
variable {C U : Set ℝ} {t a l : ℝ} {e : Change} {v : Plane}
variable {r : ℝ → ℝ}

def GraphCover (Ω : Region) (C : Set ℝ) (r : ℝ → ℝ) (x : ℝ) (U : Set ℝ) : Prop :=
  ∀ᵐ y ∂volume,
    (y ∈ U ↔ ∃ z ∈ C, (x,y) - (z,r z) ∈ Ω) ∧
    ∀ z ∈ C, ∀ w ∈ C, (x,y) - (z,r z) ∈ Ω → (x,y) - (w,r w) ∈ Ω → z = w

theorem GraphCover.total (h : GraphCover Ω C r x U) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hl : LocFinite C) :
    LinearWindow.sum (lengthAt Ω) (light C) x = volume.real U := by
  classical
  have hb : Bornology.IsBounded (cols Ω) :=
    (ha.1.isCompact_closure.image continuous_fst).isBounded.subset (image_mono subset_closure)
  let F := hl _ ((finite_singleton x).isBounded.sub hb)
  let s := F.toFinset
  let W := fun z => pushed (levels Ω (x-z)) (r z)
  have hw (z y) : y ∈ W z ↔ (x,y) - (z,r z) ∈ Ω := Iff.rfl
  have hW (z) : MeasurableSet (W z) := pushed_meas (level_meas hm _) _
  have hC (z) (hz : z ∈ s) := (F.mem_toFinset.mp hz).1
  have hs (z) (hz : z ∈ C) (hx : x-z ∈ cols Ω) : z ∈ s :=
    F.mem_toFinset.mpr ⟨hz,x,rfl,x-z,hx,sub_sub_cancel x z⟩
  have hdis : (↑s : Set ℝ).Pairwise (AEDisjoint volume on W) := by
    intro z hz w hw' hn
    apply measure_mono_null _ (ae_iff.mp h)
    rintro y ⟨hy,hy'⟩ he
    exact hn (he.2 z (hC z hz) w (hC w hw') ((hw _ _).mp hy) ((hw _ _).mp hy'))
  have he : U =ᶠ[ae volume] ⋃ z ∈ s, W z := by
    filter_upwards [h] with y hy
    apply propext
    change y ∈ U ↔ y ∈ ⋃ z ∈ s, W z
    rw [hy.1,mem_iUnion₂]
    exact ⟨fun ⟨z,hz,hz'⟩ => ⟨z,hs z hz ⟨_,hz',rfl⟩,(hw z y).mpr hz'⟩,
      fun ⟨z,hz,hz'⟩ => ⟨z,hC z hz,(hw z y).mp hz'⟩⟩
  have hfin (z) : volume (W z) ≠ ⊤ :=
    (push_bounded (level_bounded ha _) _).measure_lt_top.ne
  rw [measureReal_def,measure_congr he,
    measure_biUnion_finset₀ hdis (fun z _ => (hW z).nullMeasurableSet),
    ENNReal.toReal_sum (fun z _ => hfin z),LinearWindow.sum]
  have hsub : support (fun z => light C z * lengthAt Ω (x-z)) ⊆ (↑s : Set ℝ) := by
    intro z hz
    exact hs z (by_contra fun hn => left_ne_zero_of_mul hz (light_off hn))
      (foot_subset _ (by_contra fun hn => right_ne_zero_of_mul hz (length_off hn)))
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [light_on (hC z hz),one_mul]
  exact (push_real (level_meas hm (x-z)) (r z)).symm

theorem indicator_equation_at {w : ℝ → ℝ} (hw : Tame w) (h : UniformHeight Ω a)
    (he : Constant (lengthAt Ω) w l) : Constant (light (foot Ω)) w (l/a) := by
  letI := hw.1.countable.to_subtype
  have hh : ∀ᵐ x ∂volume, ∀ z : ↥(support w),
      lengthAt Ω (x-z.val) = light (foot Ω) (x-z.val) * a := by
    apply ae_all_iff.mpr
    intro z
    filter_upwards [(measurePreserving_sub_right volume z.val).quasiMeasurePreserving.ae h.2]
      with x hx
    by_cases hz : x-z.val ∈ foot Ω
    · rw [hx hz,light_on hz,one_mul]
    rw [length_off hz,light_off hz,zero_mul]
  filter_upwards [hh,he] with x hx hx'
  rw [eq_div_iff h.1.ne',← hx',LinearWindow.sum,LinearWindow.sum,finsum_mul]
  apply finsum_congr
  intro z
  by_cases hz : w z = 0
  · simp only [hz,zero_mul]
  rw [mul_assoc,hx ⟨z,hz⟩]

end PlanarTiling.Project
