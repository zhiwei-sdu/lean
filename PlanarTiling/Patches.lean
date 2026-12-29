import PlanarTiling.Dichotomy

/-! Agreement on bounded windows and pointed compactness for bounded
integer configurations. No topology is put on the uncountable set of
values of the whole configuration space. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter Metric
open scoped Pointwise

def LocalCopy (g f : Config) : Prop :=
  ∀ W : Region, Bornology.IsBounded W → ∃ a, ∀ x ∈ W, g x = f (x+a)

def MinimalHull (f : Config) : Prop := ∀ g, LocalCopy g f → LocalCopy f g

def AgreeLimit {I : Type*} (l : Filter I) (g : Config) (F : I → Config) : Prop :=
  ∀ W : Region, Bornology.IsBounded W → ∀ᶠ i in l, ∀ x ∈ W, g x = F i x

def move (f : Config) (a : Plane) : Config := fun x => f (x+a)

variable {I : Type*} {l : Filter I} {f g : Config} {F : I → Config} {a : I → Plane}

theorem eventually_constant {α : Type*} {s : Set α} (hs : s.Finite)
    (u : Ultrafilter I) (b : I → α) (h : ∀ i, b i ∈ s) :
    ∃ x, ∀ᶠ i in (u : Filter I), b i = x := by
  letI := hs.fintype
  have he : ∀ᶠ i in (u : Filter I), ∃ x : s, b i = x.val :=
    Eventually.of_forall fun i => ⟨⟨b i,h i⟩,rfl⟩
  obtain ⟨x,hx⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact ⟨x,hx⟩

theorem pointwise_to_patches {D : Region} (hd : LocFinite D)
    (hs : ∀ i, support (F i) ⊆ D) [l.NeBot] (he : ∀ x, ∀ᶠ i in l, g x = F i x) :
    AgreeLimit l g F := by
  intro W hW
  have hw := hd W hW
  have hh : ∀ᶠ i in l, ∀ x ∈ D ∩ W, g x = F i x :=
    hw.eventually_all.mpr fun x _ => he x
  filter_upwards [hh] with i hi x hx
  by_cases h : x ∈ D
  · exact hi x ⟨h,hx⟩
  have hz (j : I) : F j x = 0 := by
    by_contra hn
    exact h (hs j hn)
  obtain ⟨j,hj⟩ := (he x).exists
  rw [hj,hz,hz]

theorem compact_patches {D : Region} (hd : LocFinite D) (hs : ∀ i, support (F i) ⊆ D)
    {B : ℕ} (hb : ∀ i x, (F i x).natAbs ≤ B) (u : Ultrafilter I) :
    ∃ g, AgreeLimit u g F := by
  have he (x : Plane) : ∃ c, ∀ᶠ i in (u : Filter I), c = F i x := by
    obtain ⟨c,hc⟩ := eventually_constant (finite_Icc (-(B:ℤ)) B) u (fun i => F i x)
      (fun i => by have := hb i x; change -(B:ℤ) ≤ F i x ∧ F i x ≤ B; omega)
    exact ⟨c,hc.mono fun _ h => h.symm⟩
  choose g hg using he
  exact ⟨g,pointwise_to_patches hd hs hg⟩

theorem pointed_compact (hl : FLC (support f)) (hb : Limited f)
    (ha : ∀ i, a i ∈ support f) (u : Ultrafilter I) :
    ∃ g, AgreeLimit u g (fun i => move f (a i)) := by
  obtain ⟨B,hB⟩ := hb
  refine compact_patches hl ?_ (B := B) (fun i x => hB (x+a i)) u
  intro i x hx
  exact ⟨x+a i,hx,a i,ha i,add_sub_cancel_right _ _⟩

theorem AgreeLimit.point (h : AgreeLimit l g F) (x : Plane) :
    ∀ᶠ i in l, g x = F i x :=
  (h _ (finite_singleton x).isBounded).mono fun _ he => he x rfl

theorem AgreeLimit.local [l.NeBot] (h : AgreeLimit l g (fun i => move f (a i))) :
    LocalCopy g f := by
  intro W hW
  obtain ⟨i,hi⟩ := (h W hW).exists
  exact ⟨a i,hi⟩

end PlanarTiling.Shift
