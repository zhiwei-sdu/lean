import PlanarTiling.FootCongruence

/-! Lemma 8.4. The vertical and oblique columns can come from different
complements. The period may be any nonzero period along the latter line. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
open LinearWindow LineMass
variable {C U : Set ℝ} {t a l : ℝ} {e : Change} {v : Plane}

theorem projected_step_borel (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hs : SomeColumn Ω) (hc : Covers (e '' Ω) B) (hi : Isolated (e '' Ω) (cols B) b)
    (hv : v.1 ≠ 0) (hp : (e v).1 = 0) (hr : Repeats (levels B b) (e v).2) :
    ∃ q : ℚ, |v.1| / volume.real (foot Ω) = q := by
  have he := nonvertical hv hp
  have hl := slant_local (hc.locFinite (e.admissible ha)) e b
  have ht := abs_pos.mpr hv
  have hu := slant_repeats he hp hr
  obtain ⟨z,hz⟩ := levels_nonempty hi.mem
  have hne : (slantSites e B b).Nonempty := ⟨_,(site_iff he).mpr ⟨z,hz,rfl⟩⟩
  obtain ⟨a,ha'⟩ := uniform_of_some ha hm hs
  exact count_ratio (foot_meas hm) (foot_bounded ha) (foot_pos hm ha) hl hne ht hu
    (indicator_equation_at (tame_light (hu.flc hl ht)) ha' (oblique_total ha hm he hc hi))

theorem lemma84 (ha : Admissible Ω) (hs : SomeColumn Ω)
    (hc : Covers (e '' Ω) B) (hi : Isolated (e '' Ω) (cols B) b)
    (hv : v.1 ≠ 0) (hp : (e v).1 = 0) (hr : Repeats (levels B b) (e v).2) :
    ∃ q : ℚ, |v.1| / volume.real (foot Ω) = q := by
  obtain ⟨V,_,hm,ha',he,_⟩ := borel_subtile ha
  have h := change_ae e he
  rw [measureReal_def,← measure_congr (foot_ae he)]
  exact projected_step_borel ha' hm (some_ae he hs) (hc.congr_tile h)
    ((isolated_ae h _ _).mpr hi) hv hp hr

theorem lemma84_period (ha : Admissible Ω) (hs : SomeColumn Ω) (hc : Covers Ω A)
    (hi : Isolated (e '' Ω) (cols (e '' A)) b) (hv : v.1 ≠ 0)
    (hr : Period {p ∈ A | (e p).1 = b} v) :
    ∃ q : ℚ, |v.1| / volume.real (foot Ω) = q := by
  obtain ⟨_,⟨z,hz,rfl⟩,hh⟩ := hi.mem
  have hp : (e v).1 = 0 := by
    have ht := ((hr z).mp ⟨hz,hh⟩).2
    rw [map_add,Prod.fst_add,hh] at ht
    exact add_left_cancel (ht.trans (add_zero _).symm)
  refine lemma84 ha hs (e.covers hc) hi hv hp ?_
  intro y
  have he : e.symm (b,y+(e v).2) = e.symm (b,y) + v := by
    rw [show ((b,y+(e v).2) : Plane) = (b,y)+e v by ext <;> simp [hp],
      map_add,e.symm_apply_apply]
  have h := hr (e.symm (b,y))
  simp only [mem_setOf_eq,map_add,e.apply_symm_apply,Prod.fst_add,hp,add_zero,and_true] at h
  change (b,y) ∈ e '' A ↔ (b,y+(e v).2) ∈ e '' A
  rwa [e.image,mem_preimage,mem_preimage,he]

end PlanarTiling.Project
