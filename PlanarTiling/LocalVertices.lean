import PlanarTiling.FullTemplates

/-! Genuine boundary vertices. In a neighbourhood of each point the tile
agrees with the corresponding half-open quadrant. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}

/-- A top left or top right vertex, accounting for endpoint conventions. -/
def UpperVertex (Ω : Region) (a : Plane) : Prop :=
  ∃ right : Bool, ∀ᶠ z in 𝓝 a, z ∈ Ω ↔ (if right then z.1 < a.1 else a.1 ≤ z.1) ∧ z.2 < a.2

theorem near_zero_cell {n : ℕ} (hn : n ∈ cols false) (hc : cell false n = 0)
    {x : ℝ} (hx : x ∈ Icc (n:ℝ) (n + alpha)) :
    ∀ᶠ z in 𝓝 ((x,1/(D:ℝ)) : Plane), z ∈ starTile ↔
      (n : ℝ) ≤ z.1 ∧ z.1 < n + alpha ∧ z.2 < 1/(D:ℝ) := by
  have hD := D_pos
  have ha := alpha_range
  have hβ := (offset_range n (col_le hn)).2
  have h2 : 1/(D:ℝ) < 2/D := div_lt_div_of_pos_right (by norm_num) hD
  have hsmall : 2/(D:ℝ) < 1 := by rw [parameters.2.2.2]; norm_num
  have hc' : cell' false n = k+1 := by
    rw [cell',hc,parameters.2.1,parameters.2.2.2]
  have hb : 2/(D:ℝ) ≤ (cell' false n:ℝ)/D :=
    div_le_div_of_nonneg_right (by rw [hc',parameters.2.1]; norm_num) hD.le
  have f : Tendsto Prod.fst (𝓝 ((x,1/(D:ℝ)) : Plane)) (𝓝 x) := continuousAt_fst
  have g : Tendsto Prod.snd (𝓝 ((x,1/(D:ℝ)) : Plane)) (𝓝 (1/(D:ℝ))) := continuousAt_snd
  filter_upwards [f.eventually_const_lt (show (n:ℝ)-1+alpha < x by linarith [hx.1]),
    f.eventually_lt_const (show x < (n:ℝ)+1 by linarith [hx.2]),
    g.eventually_const_lt hβ, g.eventually_lt_const h2] with z hz hw hu hv
  constructor
  · rintro ⟨t,m,hm,hx',hy⟩
    have H := (sectionBand_iff t m z.2).mpr hy
    have hlow : height t ≤ z.2 := by
      rcases H with H | H
      · exact (column_heights t m (col_le hm) false).1.trans H.1
      · exact (column_heights t m (col_le hm) true).1.trans H.1
    cases t
    · change 0 ≤ z.1 - m ∧ z.1 - m < alpha at hx'
      have he : n = m := by
        rcases lt_trichotomy n m with h|h|h
        · have : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
          linarith
        · exact h
        · have : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
          linarith
      subst m
      refine ⟨by linarith,by linarith,?_⟩
      simp only [sectionSet,height,Bool.false_eq_true,if_false,sub_zero,hc,Nat.cast_zero,
        zero_add,mem_union,mem_Ico] at hy
      exact hy.elim And.right (fun h => False.elim ((not_le_of_gt (hv.trans_le hb)) h.1))
    · change 1 ≤ z.2 at hlow
      linarith
  · rintro ⟨ha',hb',hy⟩
    refine ⟨false,n,hn,show 0 ≤ z.1 - n ∧ z.1 - n < alpha from ⟨by linarith,by linarith⟩,
      Or.inl ?_⟩
    simpa [hc,height] using And.intro hu.le hy

theorem zero_cell_vertices {n : ℕ} (hn : n ∈ cols false) (hc : cell false n = 0) :
    UpperVertex starTile ((n:ℝ),1/(D:ℝ)) ∧
    UpperVertex starTile ((n:ℝ)+alpha,1/(D:ℝ)) := by
  have ha : (n:ℝ) < n + alpha := lt_add_of_pos_right _ alpha_range.1
  constructor
  · refine ⟨false,?_⟩
    have f : Tendsto Prod.fst (𝓝 (((n:ℝ),1/(D:ℝ)) : Plane)) (𝓝 (n:ℝ)) := continuousAt_fst
    filter_upwards [near_zero_cell hn hc (left_mem_Icc.mpr ha.le),
      f.eventually_lt_const ha] with z hz hw
    simpa only [hw,true_and,Bool.false_eq_true,if_false] using hz
  · refine ⟨true,?_⟩
    have f : Tendsto Prod.fst (𝓝 (((n:ℝ)+alpha,1/(D:ℝ)) : Plane)) (𝓝 ((n:ℝ)+alpha)) :=
      continuousAt_fst
    filter_upwards [near_zero_cell hn hc (right_mem_Icc.mpr ha.le),
      f.eventually_const_lt ha] with z hz hw
    simpa only [hw.le,true_and,if_true] using hz

theorem three_vertices :
    UpperVertex starTile (0,1/(D:ℝ)) ∧ UpperVertex starTile (alpha,1/(D:ℝ)) ∧
    UpperVertex starTile (((4*R:ℕ):ℝ),1/(D:ℝ)) := by
  have h₀ : 0 ∈ cols false := (mem₀ _).mpr (by unfold In₀; decide)
  have h₄ : 4*R ∈ cols false := (mem₀ _).mpr (by unfold In₀; decide)
  have hl := zero_cell_vertices h₀ (by decide)
  simp only [Nat.cast_zero,zero_add] at hl
  exact ⟨hl.1,hl.2,(zero_cell_vertices h₄ (by decide)).1⟩

end PlanarTiling
