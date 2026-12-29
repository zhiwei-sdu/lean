import PlanarTiling.Patterns
import PlanarTiling.Fundamental

/-! Indexed tilings remember labels, even in a limit. Coincident centers
would give duplicate labels on a set of positive measure. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Filter Topology Metric
variable {I J : Type*} {Ω Λ : Region} {a : I → Plane} {b : J → Plane}

def Indexed (Ω : Region) (a : I → Plane) : Prop :=
  ∀ᵐ x ∂volume, ∃! i, x-a i ∈ Ω

theorem indexed_of_covers (hc : Covers Ω Λ) (hi : Function.Injective a)
    (he : Λ = range a) : Indexed Ω a := by
  subst Λ
  filter_upwards [hc.2] with x hx
  obtain ⟨y,⟨⟨i,rfl⟩,hi'⟩,hu⟩ := hx
  exact ⟨i,hi',fun j hj => hi (hu _ ⟨⟨j,rfl⟩,hj⟩)⟩

theorem Indexed.injective (h : Indexed Ω a) (ha : Admissible Ω) :
    Function.Injective a := by
  intro i j he
  by_contra hn
  have hs : volume ((fun x : Plane => x-a i) ⁻¹' Ω) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro x hx hu
    exact hn (hu.unique hx (by rw [← he]; exact hx))
  rw [(plane_translate _).measure_preimage ha.2.1] at hs
  exact ha.2.2.ne' hs

theorem Indexed.covers [Countable I] (h : Indexed Ω a) : Covers Ω (range a) := by
  refine ⟨countable_range a,?_⟩
  filter_upwards [h] with x hx
  obtain ⟨i,hi,hu⟩ := hx
  refine ⟨a i,⟨⟨i,rfl⟩,hi⟩,?_⟩
  rintro _ ⟨⟨j,rfl⟩,hj⟩
  exact congrArg a (hu j hj)

theorem Indexed.reindex (h : Indexed Ω a) (e : J → I) (he : Function.Bijective e)
    (eq : ∀ j, b j = a (e j)) : Indexed Ω b := by
  filter_upwards [h] with x hx
  obtain ⟨i,hi,hu⟩ := hx
  obtain ⟨j,rfl⟩ := he.2 i
  refine ⟨j,by simpa only [eq] using hi,fun k hk => he.1 (hu _ ?_)⟩
  simpa only [eq] using hk

theorem Indexed.no_overlap (h : Indexed Ω a) (i j : I) (hne : i ≠ j) :
    ∀ᵐ x ∂volume, ¬(x-a i ∈ Ω ∧ x-a j ∈ Ω) := by
  filter_upwards [h] with x hx hy
  exact hne (hx.unique hy.1 hy.2)

/-- A finite list of labels suffices on each fixed window. -/
theorem indexed_limit {Y : Type*} {l : Filter Y} [l.NeBot]
    {p : Y → I → Plane} (hm : NullMeasurableSet Ω volume)
    (hp : ∀ i, Tendsto (fun n => p n i) l (𝓝 (a i)))
    (ht : ∀ᶠ n in l, Indexed Ω (p n))
    (hw : ∀ r : ℕ, ∃ s : Finset I, ∀ᶠ n in l, ∀ x ∈ ball (0:Plane) (r:ℝ),
      ∀ i, x-a i ∈ Ω ∨ x-p n i ∈ Ω → i ∈ s) : Indexed Ω a := by
  apply local_to_global
  intro r
  obtain ⟨s,hs⟩ := hw r
  let f := fun i : ↥s => a i.val
  let g := fun n (i : ↥s) => p n i.val
  let P := fun q : Set ↥s => ∃! i, i ∈ q
  have e : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball (0:Plane) (r:ℝ) →
      P (pattern (fun _ => Ω) (g n) x) := by
    filter_upwards [ht,hs] with n hn hn'
    filter_upwards [hn] with x hx hx'
    obtain ⟨i,hi,hu⟩ := hx
    exact ⟨⟨i,hn' x hx' i (Or.inr hi)⟩,hi,fun j hj => Subtype.ext (hu j.val hj)⟩
  have h := finite_law plane_translate (fun _ => hm) isOpen_ball.nullMeasurableSet
    isBounded_ball.measure_lt_top.ne (a := f) (b := g) (fun i => hp i.val) P e
  obtain ⟨n,hn⟩ := hs.exists
  filter_upwards [h] with x hx hx'
  obtain ⟨i,hi,hu⟩ := hx hx'
  exact ⟨i.val,hi,fun j hj => congrArg Subtype.val (hu ⟨j,hn x hx' j (Or.inl hj)⟩ hj)⟩

end PlanarTiling
