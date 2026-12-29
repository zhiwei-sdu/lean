import PlanarTiling.PhaseCircle
import PlanarTiling.Delone
import PlanarTiling.Complexity

/-! Limits of site lists. Separation is uniform over all complements
of a given measurable tile. No assumption on its boundary is used. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

def limit (l : Filter X) (B : X → Region) : Region :=
  {a | ∃ f : X → Plane, (∀ᶠ n in l, f n ∈ B n) ∧ Tendsto f l (𝓝 a)}

def Gap (A : Region) (δ : ℝ) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b

theorem Gap.locFinite {δ : ℝ} (h : Gap A δ) (hd : 0 < δ) : LocFinite A := by
  classical
  intro W hw
  obtain ⟨T,ht,hT⟩ := totallyBounded_iff.mp hw.isCompact_closure.totallyBounded
    (δ/2) (half_pos hd)
  have he (x) (hx : x ∈ A ∩ W) : ∃ a ∈ T, dist x a < δ/2 := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hT (subset_closure hx.2))
    obtain ⟨ha',hb⟩ := mem_iUnion.mp ha
    exact ⟨a,ha',hb⟩
  choose! f hf hg using he
  refine (ht.subset (image_subset_iff.mpr hf)).of_finite_image ?_
  intro x hx y hy heq
  by_contra hn
  have hh := hg x hx
  rw [heq] at hh
  linarith [hg y hy,h x hx.1 y hy.1 hn,dist_triangle x (f y) y,dist_comm (f y) y]

theorem limits_distinct {Y : Type*} [MetricSpace Y] {f g : X → Y} {a b : Y}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hne : a ≠ b) :
    ∀ᶠ n in l, f n ≠ g n := by
  filter_upwards [(hf.dist hg).eventually (lt_mem_nhds (dist_pos.mpr hne))] with n hn
  exact dist_pos.mp hn

theorem limit_gap [l.NeBot] {δ : ℝ} (h : ∀ᶠ n in l, Gap (B n) δ) :
    Gap (limit l B) δ := by
  rintro a ⟨f,hf,ht⟩ b ⟨g,hg,hs⟩ hn
  apply ge_of_tendsto (ht.dist hs)
  filter_upwards [h,hf,hg,limits_distinct ht hs hn] with n he h₁ h₂ h₃
  exact he _ h₁ _ h₂ h₃

theorem limit_finite [l.NeBot] (ha : Admissible Ω) (hc : ∀ᶠ n in l, Covers Ω (B n)) :
    LocFinite (limit l B) := by
  obtain ⟨δ,hδ,hg⟩ := uniform_gap ha
  exact (limit_gap (hc.mono fun _ hn => hg _ hn)).locFinite hδ

end PlanarTiling.Sites
