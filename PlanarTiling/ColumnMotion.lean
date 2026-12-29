import PlanarTiling.LoneLayer

/-! On a fixed locally finite horizontal projection, a matched
pair in a common graph component eventually has a fixed difference.
Only vertical relative motions can occur. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

variable {X : Type*} {l : Filter X} {C : X → Region} {m : X → ↥A → Plane}

theorem eventually_fixed {Y : Type*} [MetricSpace Y] {D : Set Y}
    {f : X → Y} {a : Y} (hl : LocFinite D) (h : Tendsto f l (𝓝 a))
    (hm : ∀ᶠ n in l, f n ∈ D) : ∀ᶠ n in l, f n = a := by
  have hf := (hl (ball a 1) isBounded_ball).diff (t := {a})
  have he := hf.isClosed.isOpen_compl.eventually_mem
    (show a ∈ ((D ∩ ball a 1) \ {a})ᶜ from fun hx => hx.2 rfl)
  filter_upwards [hm,h.eventually (ball_mem_nhds a one_pos),h.eventually he] with n hn hn' he'
  exact by_contra fun hh => he' ⟨⟨hn,hn'⟩,hh⟩

theorem on_fixed_column (h : Tracks l A C m) (hl : LocFinite S)
    (hs : ∀ᶠ n in l, cols (C n) ⊆ S) (a : ↥A) :
    ∀ᶠ n in l, (m n a).1 = a.val.1 := by
  apply eventually_fixed hl ((continuous_fst.tendsto a.val).comp (h.near a))
  filter_upwards [hs,h.mem a] with n hn he
  exact hn ⟨_,he,rfl⟩

theorem common_motion [l.NeBot] (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (h : Tracks l A C m) (hc : ∀ᶠ n in l, Covers Ω (C n)) (he : Clean l m)
    (hl : LocFinite S) (hs : ∀ᶠ n in l, cols (C n) ⊆ S) {a b : ↥A}
    (hab : b.val.1 ∈ component Ω (cols A) a.val.1) :
    ∀ᶠ n in l, error m n a = error m n b := by
  obtain ⟨d,_,hp,ht⟩ := limiting_displacements h ha hc he
  by_cases hd : d.1 = 0
  · have hv : ParallelPaint Ω (color l m) axis := by
      intro z hz
      exact hp z (by rw [det,hd,(axis_zero _).mp hz,zero_mul,mul_zero,sub_zero])
    exact color_eq.mp (((coherent_iff hm (h.covers ha hc)).mpr hv).on_component hm ha hab)
  filter_upwards [ht a b,on_fixed_column h hl hs a,on_fixed_column h hl hs b]
    with n hn he₁ he₂
  have hx : (error m n a - error m n b).1 = 0 := by
    simp only [error,Prod.fst_sub,he₁,he₂,sub_self]
  rw [det,hx,mul_zero,sub_zero] at hn
  exact sub_eq_zero.mp (Prod.ext hx ((mul_eq_zero.mp hn).resolve_left hd))

end PlanarTiling.Project
