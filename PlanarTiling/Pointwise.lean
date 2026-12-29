import PlanarTiling.Local

/-! Half-open rectangles are constant to the upper right of every point.
Local finiteness makes this simultaneous for every relevant translate. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise Topology
namespace PlanarTiling

def window (x : Plane) (t : ℝ) : Region :=
  Ioo x.1 (x.1+t) ×ˢ Ioo x.2 (x.2+t)

theorem one_sided (x a c : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Ioo x (x+t), (a ≤ y-c ↔ a ≤ x-c) := by
  by_cases h : a ≤ x-c
  · exact Eventually.of_forall fun y' y hy => iff_of_true (by linarith [hy.1]) h
  · have hpos : 0 < a+c-x := by linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
    intro y hy
    exact iff_of_false (by linarith [ht.2,hy.2]) h

theorem stable_interval (x a b c : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Ioo x (x+t), (y-c ∈ Ico a b ↔ x-c ∈ Ico a b) := by
  filter_upwards [one_sided x a c,one_sided x b c] with t ha hb
  intro y hy
  simp only [mem_Ico,← not_le,ha y hy,hb y hy]

theorem stable_translate {Ω : Region} (hr : RectangleUnion Ω) (x c : Plane) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ window x t, (y-c ∈ Ω ↔ x-c ∈ Ω) := by
  obtain ⟨n,a,b,d,e,_,rfl⟩ := hr
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin n, ∀ y ∈ window x t,
      (y-c ∈ Ico (a i) (b i) ×ˢ Ico (d i) (e i) ↔
       x-c ∈ Ico (a i) (b i) ×ˢ Ico (d i) (e i)) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [stable_interval x.1 (a i) (b i) c.1,
      stable_interval x.2 (d i) (e i) c.2] with t hx hy
    intro y hxy
    exact and_congr (hx y.1 hxy.1) (hy y.2 hxy.2)
  filter_upwards [h] with t ht
  intro y hy
  simp only [mem_iUnion]
  exact exists_congr fun i => ht i y hy

theorem at_every_point {Ω Λ : Region} (ha : Admissible Ω)
    (hr : RectangleUnion Ω) (hc : Covers Ω Λ) (x : Plane) :
    ∃! a : Plane, a ∈ Λ ∧ x-a ∈ Ω := by
  let s : Region := Icc x.1 (x.1+1) ×ˢ Icc x.2 (x.2+1)
  have bs : Bornology.IsBounded s :=
    isCompact_Icc.isBounded.prod isCompact_Icc.isBounded
  have fx := centers_finite ha hc (bs.sub ha.1)
  have st : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Λ ∩ (s - Ω),
      ∀ y ∈ window x t, (y-a ∈ Ω ↔ x-a ∈ Ω) :=
    fx.eventually_all.mpr fun a _ => stable_translate hr x a
  obtain ⟨t,ht,ht'⟩ := (st.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one)).exists
  have hp : 0 < volume (window x t) := by
    have ho : IsOpen (window x t) := isOpen_Ioo.prod isOpen_Ioo
    exact ho.measure_pos volume ⟨(x.1+t/2,x.2+t/2),by
      simp only [window,mem_prod,mem_Ioo]; have := ht'.1; constructor <;> constructor <;> linarith⟩
  by_contra h
  apply hp.ne'
  apply measure_mono_null _ (ae_iff.mp hc.2)
  intro y hy hu
  have hx : x ∈ s := ⟨⟨le_rfl,by linarith⟩,le_rfl,by linarith⟩
  have hys : y ∈ s := by
    simp only [s,mem_prod,mem_Icc]
    obtain ⟨⟨p,q⟩,r,w⟩ := hy
    exact ⟨⟨p.le,by linarith [ht'.2]⟩,r.le,by linarith [ht'.2]⟩
  apply h
  obtain ⟨a,⟨h1,h2⟩,hu⟩ := hu
  refine ⟨a,⟨h1,(ht a ⟨h1, y,hys,y-a,h2,sub_sub_cancel _ _⟩ y hy).mp h2⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  exact hu b ⟨hb,(ht b ⟨hb, x,hx,x-b,hb',sub_sub_cancel _ _⟩ y hy).mpr hb'⟩

end PlanarTiling
