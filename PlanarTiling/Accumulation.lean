import PlanarTiling.SliceLabels
import PlanarTiling.LineSeparation

/-! A sequence of singular transverse lines supplies the hypotheses
of one-dimensional separation for all the other directions. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Function Filter Metric MeasureTheory Topology Shift
variable {J K : Type*} [Fintype J] [Fintype K] {c : K → ℤ}
    {M : K → J → ℝ → ℤ} {a : J → ℝ} {Z : ℝ → K → ℤ} {r : ℝ}

def Accumulates (f : ℝ → ℤ) : Prop :=
  ∃ᶠ t in 𝓝[≠] (0 : ℝ), ¬ ConstantNear volume t f

theorem accumulated_lines (hr : 0 < r) (hi : Injective a)
    (hm : ∀ k j, Measurable (M k j)) (hb : ∀ k j y, (M k j y).natAbs ≤ 1)
    (hz : ∀ t k, (Z t k).natAbs ≤ 1)
    (h : ∀ᵐ s ∂volume, s ∈ ball (0 : ℝ) r → TypicalLine r Z c M a s)
    {k : K} (hk : Accumulates (fun s => Z s k)) :
    ∀ l j, ConstantNear volume 0 (M l j) := by
  classical
  let S := {t | ¬ ConstantNear volume t (fun s => Z s k)}
  let L := 𝓝[≠] (0:ℝ) ⊓ 𝓟 S
  letI : L.NeBot := frequently_iff_neBot.mp hk
  have hle : L ≤ 𝓝 (0:ℝ) := inf_le_left.trans nhdsWithin_le_nhds
  have hs : ∀ᶠ t in L, t ∈ S := le_principal_iff.mp inf_le_right
  have ht : ∀ᶠ t in L, t ∈ ball (0 : ℝ) r :=
    (isOpen_ball.eventually_mem (mem_ball_self hr)).filter_mono hle
  have hn : ∀ᶠ t in L, t ≠ 0 :=
    (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).filter_mono inf_le_left
  have hm' : ∀ᶠ t in L, ∃ d : K → ℤ,
      ∀ᵐ y ∂volume, y ∈ ball (0 : ℝ) r → remainder c M a t y = d := by
    filter_upwards [ht,hs] with t h₁ h₂
    exact singular_line hm hb hz h h₁ h₂
  let P := fun (t : ℝ) (d : K → ℤ) =>
    ∀ᵐ y ∂volume, y ∈ ball (0 : ℝ) r → remainder c M a t y = d
  let D := fun t => if hh : ∃ d, P t d then Classical.choose hh else 0
  have hD : ∀ᶠ t in L, P t (D t) := by
    filter_upwards [hm'] with t h'
    simp only [D,dif_pos (show ∃ d, P t d from h')]
    exact Classical.choose_spec h'
  let b := fun t j => a j*t
  have hl (j) : Tendsto (fun t => b t j) L (𝓝 0) := by
    simpa only [b,id_eq,mul_zero] using (tendsto_id.mono_left hle).const_mul (a j)
  have hin : ∀ᶠ t in L, Injective (b t) := by
    filter_upwards [hn] with t h' i j he
    exact hi (mul_right_cancel₀ h' he)
  intro l j
  have he : ∀ᶠ t in L, ∀ᵐ y ∂volume, y ∈ ball (0 : ℝ) r →
      ∑ i, M l i (y+b t i) = D t l - c l := by
    filter_upwards [hD] with t h'
    filter_upwards [h'] with y hy hy'
    exact eq_sub_of_add_eq' (congrFun (hy hy') l)
  obtain ⟨s,hp,he'⟩ := separate_line hr (hm l) (hb l) hl hin _ he
  exact ⟨s,hp,he' j⟩

end PlanarTiling.Ray
