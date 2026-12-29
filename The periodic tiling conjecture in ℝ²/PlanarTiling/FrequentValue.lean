import PlanarTiling.ParameterBox

/-! Select a measurable integer label from three possible values.
A fixed quarter of the parameter interval suffices. -/
noncomputable section
namespace PlanarTiling.Ray
open Set MeasureTheory Function

def atomSet (D : ℝ → ℝ → ℤ) (a t : ℝ) (k : ℤ) : Set ℝ :=
  {y ∈ Ico 0 a | D t y = k}

def frequentValue (D : ℝ → ℝ → ℤ) (a t : ℝ) : ℤ :=
  if ENNReal.ofReal a / 4 ≤ volume (atomSet D a t 0) then 0
  else if ENNReal.ofReal a / 4 ≤ volume (atomSet D a t 1) then 1 else -1

theorem frequentValue_bound (D : ℝ → ℝ → ℤ) (a t : ℝ) : (frequentValue D a t).natAbs ≤ 1 := by
  unfold frequentValue
  split
  · decide
  · split <;> decide

theorem frequentValue_meas {D : ℝ → ℝ → ℤ} (h : Measurable (fun z : ℝ × ℝ => D z.1 z.2))
    (a : ℝ) : Measurable (frequentValue D a) := by
  have hm (k : ℤ) : Measurable (fun t => volume (atomSet D a t k)) := by
    have hm' : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ico 0 a ∧ D z.1 z.2 = k} :=
      (measurableSet_Ico.preimage measurable_snd).inter (h (measurableSet_singleton k))
    exact measurable_measure_prodMk_left hm'
  exact Measurable.ite (measurableSet_le measurable_const (hm 0)) measurable_const
    (Measurable.ite (measurableSet_le measurable_const (hm 1)) measurable_const measurable_const)

theorem frequentValue_mass {D : ℝ → ℝ → ℤ} {a : ℝ}
    (ha : 0 < a) (hb : ∀ t y, (D t y).natAbs ≤ 1) (t : ℝ) :
    ENNReal.ofReal a / 4 ≤ volume (atomSet D a t (frequentValue D a t)) := by
  unfold frequentValue
  split
  · assumption
  · rename_i h₀
    split
    · assumption
    · rename_i h₁
      by_contra h₂
      let c := ENNReal.ofReal a / 4
      let A := atomSet D a t
      have hs : Ico 0 a ⊆ (A 0 ∪ A 1) ∪ A (-1) := by
        intro y hy
        rcases (show D t y = 0 ∨ D t y = 1 ∨ D t y = -1 by have := hb t y; omega) with h|h|h
        · exact Or.inl (Or.inl ⟨hy,h⟩)
        · exact Or.inl (Or.inr ⟨hy,h⟩)
        · exact Or.inr ⟨hy,h⟩
      have hc : c ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (by norm_num)
      have hp : c ≠ 0 := (ENNReal.div_pos (ENNReal.ofReal_pos.mpr ha).ne' (by simp)).ne'
      have hlt : c+c+c < c+c+c+c :=
        ENNReal.lt_add_right (by simp [hc]) hp
      have hu : c+c+c+c = ENNReal.ofReal a := by
        rw [show c+c+c+c = 4*c by ring]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
      have hh : volume (Ico 0 a) ≤ c+c+c := calc
        _ ≤ _ := measure_mono hs
        _ ≤ _ := measure_union_le _ _
        _ ≤ _ := add_le_add ((measure_union_le _ _).trans
          (add_le_add (le_of_not_ge h₀) (le_of_not_ge h₁))) (le_of_not_ge h₂)
      rw [Real.volume_Ico,sub_zero] at hh
      exact (hlt.trans_eq hu).not_ge hh

end PlanarTiling.Ray
