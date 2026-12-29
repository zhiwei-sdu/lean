import PlanarTiling.WindowGlue
import PlanarTiling.LineSeparation

/-! On an open interval each group of colours with a prescribed
common displacement is forced to have constant total coverage. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Filter Function Metric MeasureTheory Topology Equiv

theorem separate_interval {X I : Type*} [Fintype I] {l : Filter X} [l.NeBot]
    {W : Set ℝ} (hw : IsOpen W) (ht : IsPreconnected W)
    {F : I → ℝ → ℤ} (hm : ∀ i, Measurable (F i))
    {B : ℕ} (hb : ∀ i x, (F i x).natAbs ≤ B)
    {h : X → I → ℝ} (hlim : ∀ i, Tendsto (fun n => h n i) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n)) (c : X → ℤ)
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ W → ∑ i, F i (x+h n i) = c n) (i : I) :
    ConstantOn volume W (F i) := by
  classical
  apply constant_glue ht
  intro p hp
  obtain ⟨r,hr,hb'⟩ := Metric.isOpen_iff.mp hw _ hp
  obtain ⟨s,hp',hh⟩ := separate_line (p := p) hr hm hb hlim hi c
    (hs.mono fun _ hn => hn.mono fun _ hx h' => hx (hb' h'))
  exact ⟨s,hp',hh i⟩

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def groupTotal (F : I → ℝ → ℤ) (g : I → J) (j : J) (x : ℝ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => g i = j), F i x

omit [Fintype J] in
theorem groupTotal_bound {F : I → ℝ → ℤ} {B : ℕ} (hb : ∀ i x, (F i x).natAbs ≤ B)
    (g : I → J) (j : J) (x : ℝ) :
    (groupTotal F g j x).natAbs ≤ Fintype.card I * B := by
  let s := Finset.univ.filter (fun i => g i = j)
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,Nat.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ s).trans ?_
  have hs : (s.card:ℤ) ≤ Fintype.card I := by exact_mod_cast Finset.card_le_univ s
  calc
    _ ≤ ∑ _i ∈ s, (B:ℤ) := Finset.sum_le_sum fun i _ => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hb i x
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem groupTotal_sum (F : I → ℝ → ℤ) (g : I → J) (u : I → ℝ) (w : J → ℝ)
    (he : ∀ i, w (g i) = u i) (x : ℝ) :
    ∑ j, groupTotal F g j (x+w j) = ∑ i, F i (x+u i) := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun i => F i (x+u i))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i hi
  rw [← he i,(Finset.mem_filter.mp hi).2]

end PlanarTiling.Shift
