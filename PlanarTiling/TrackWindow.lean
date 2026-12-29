import PlanarTiling.Tracks
import PlanarTiling.Patterns

/-! A finite list accounts for the entire covering law on a window.
The same list works at the limit and throughout a filter tail. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open scoped Pointwise

theorem Tracks.finite [l.NeBot] (H : Tracks l A B m) (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n)) : LocFinite A := by
  apply (limit_finite ha hc).mono
  intro x hx
  exact ⟨_,H.mem ⟨x,hx⟩,H.near ⟨x,hx⟩⟩

theorem Tracks.inject (H : Tracks l A B m) (s : Finset ↥A) :
    ∀ᶠ n in l, Injective (fun i : ↥s => m n i.val) := by
  have he : ∀ᶠ n in l, ∀ i j : ↥s, m n i.val = m n j.val → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    exact (limits_distinct (H.near i.val) (H.near j.val)
      (fun e => h (Subtype.ext (Subtype.ext e)))).mono fun _ hn ht => (hn ht).elim
  exact he.mono fun _ hn _ _ => hn _ _

theorem Tracks.window [l.NeBot] (H : Tracks l A B m) (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n)) (W : Region) (hw : Bornology.IsBounded W) :
    ∃ s : Finset ↥A, (∀ x ∈ W, ∀ a : ↥A, x-a.val ∈ Ω → a ∈ s) ∧
      (∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ W → ∃! a : ↥s, x-m n a.val ∈ Ω) := by
  classical
  let D := closure (W-Ω)
  have hd : IsCompact D := (hw.sub ha.1).isCompact_closure
  have hD (x b : Plane) (hx : x ∈ W) (hb : x-b ∈ Ω) : b ∈ D :=
    subset_closure ⟨x,hx,x-b,hb,sub_sub_cancel x b⟩
  have hf : {a : ↥A | a.val ∈ D}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    apply (H.finite ha hc _ hd.isBounded).subset
    rintro _ ⟨a,ha',rfl⟩
    exact ⟨a.property,ha'⟩
  let s := hf.toFinset
  refine ⟨s,fun x hx a ha' => hf.mem_toFinset.mpr (hD _ _ hx ha'),?_⟩
  filter_upwards [hc,H.exhaust D hd,H.inject s,
    eventually_all.mpr (fun a : ↥s => H.mem a.val)] with n hn he hi hm
  filter_upwards [hn.2] with x hx hx'
  obtain ⟨b,⟨hb,hb'⟩,hu⟩ := hx
  obtain ⟨a,ha',he'⟩ := he b hb (hD _ _ hx' hb')
  refine ⟨⟨a,hf.mem_toFinset.mpr ha'⟩,?_,?_⟩
  · change x - m n a ∈ Ω
    rwa [he']
  intro c h'
  exact hi ((hu _ ⟨hm c,h'⟩).trans he'.symm)

end PlanarTiling.Sites
