import PlanarTiling.LabelLimit
import PlanarTiling.PureColor

/-! On a singular transverse line, two different limiting letters
force the sum of the other profiles to be constant along that line. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric MeasureTheory Topology Shift
variable {J K : Type*} [Fintype J]

def remainder (c : K → ℤ) (M : K → J → ℝ → ℤ) (a : J → ℝ) (t y : ℝ) : K → ℤ :=
  fun k => c k + ∑ j, M k j (y+a j*t)

variable [Fintype K] {c A : K → ℤ} {M : K → J → ℝ → ℤ} {a : J → ℝ}
    {Z : ℝ → K → ℤ} {r t : ℝ}

def TypicalLine (r : ℝ) (Z : ℝ → K → ℤ) (c : K → ℤ) (M : K → J → ℝ → ℤ)
    (a : J → ℝ) (t : ℝ) : Prop :=
  ∀ᵐ y ∂volume, y ∈ ball (0 : ℝ) r → Pure (Z t + remainder c M a t y)

theorem letter_limit (hm : ∀ k j, Measurable (M k j))
    (hb : ∀ k j y, (M k j y).natAbs ≤ 1)
    (h : ∀ᵐ s ∂volume, s ∈ ball (0 : ℝ) r → TypicalLine r Z c M a s)
    (ht : t ∈ ball (0 : ℝ) r)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 t ⊓ ae volume) (he : ∀ᶠ s in l, Z s = A) :
    ∀ᵐ y ∂volume, y ∈ ball (0 : ℝ) r → Pure (A + remainder c M a t y) := by
  let F := fun (i : K × J) (y : ℝ) => M i.1 i.2 (y+a i.2*t)
  let v := fun (i : K × J) (s : ℝ) => a i.2 * (s-t)
  have hF (i : K × J) : Measurable (F i) := (hm _ _).comp (measurable_id.add_const _)
  have hB (i : K × J) : (range (F i)).Finite := by
    apply (finite_Icc (-1:ℤ) 1).subset
    rintro _ ⟨y,rfl⟩
    rw [mem_Icc]
    unfold F
    have := hb i.1 i.2 (y+a i.2*t)
    omega
  have hv (i : K × J) : Tendsto (v i) l (𝓝 0) := by
    have hs : Tendsto id l (𝓝 t) := tendsto_id.mono_left (hl.trans inf_le_left)
    simpa only [id_eq,v,sub_self,mul_zero] using (hs.sub_const t).const_mul (a i.2)
  let P := fun (_ : ℝ) (q : K × J → ℤ) => Pure (A + fun k => c k + ∑ j, q (k,j))
  apply label_limit (measurePreserving_sub_right volume) isOpen_ball.measurableSet
    isBounded_ball.measure_lt_top.ne hF hB hv P
  filter_upwards [he,h.filter_mono (hl.trans inf_le_right),
    (isOpen_ball.eventually_mem ht).filter_mono (hl.trans inf_le_left)] with s hs ha hs'
  filter_upwards [ha hs'] with y hy hy'
  have he' (i : K × J) : F i (y+v i s) = M i.1 i.2 (y+a i.2*s) := by
    simp only [F,v]
    congr 1
    ring
  simpa only [P,he',remainder,hs] using hy hy'

theorem singular_line (hm : ∀ k j, Measurable (M k j))
    (hb : ∀ k j y, (M k j y).natAbs ≤ 1) (hz : ∀ s k, (Z s k).natAbs ≤ 1)
    (h : ∀ᵐ s ∂volume, s ∈ ball (0 : ℝ) r → TypicalLine r Z c M a s)
    (ht : t ∈ ball (0 : ℝ) r) {k : K} (hk : ¬ConstantNear volume t (fun s => Z s k)) :
    ∃ d : K → ℤ, ∀ᵐ y ∂volume, y ∈ ball (0 : ℝ) r → remainder c M a t y = d := by
  have hn (A) : ¬∀ᶠ s in 𝓝 t ⊓ ae volume, Z s = A := by
    intro he
    exact hk (constantNear_iff.mpr ⟨A k,he.mono fun s hs => congrFun hs k⟩)
  obtain ⟨A,B,u,v,hne,hu,hv,ha,hb'⟩ := two_letters hz hn
  have h₁ := letter_limit hm hb h ht hu ha
  have h₂ := letter_limit hm hb h ht hv hb'
  have hp : 0 < r := (dist_nonneg.trans_lt (mem_ball.mp ht))
  obtain ⟨y,hy,ha',hb''⟩ :=
    ((frequently_ae_iff.mpr (measure_ball_pos volume (0:ℝ) hp).ne').and_eventually
      (h₁.and h₂)).exists
  refine ⟨remainder c M a t y,?_⟩
  filter_upwards [h₁,h₂] with z h₃ h₄ hz'
  exact pure_intersection hne (h₃ hz') (h₄ hz') (ha' hy) (hb'' hy)

end PlanarTiling.Ray
