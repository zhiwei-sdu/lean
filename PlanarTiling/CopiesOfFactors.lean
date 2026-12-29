import PlanarTiling.Recurrence

/-! Local operations on exact patch limits. Pointed copies keep the
anchor at an occupied site of the original configuration. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter Metric
open scoped Pointwise

def PointedCopy (g f : Config) : Prop :=
  ∀ W : Region, Bornology.IsBounded W → ∃ a ∈ support f, ∀ x ∈ W, g x = f (x+a)

variable {f g : Config} {I : Type*} {l : Filter I} {F : I → Config}

theorem PointedCopy.local (h : PointedCopy g f) : LocalCopy g f := by
  intro W hw
  obtain ⟨a,_,ha⟩ := h W hw
  exact ⟨a,ha⟩

theorem PointedCopy.nonzero (h : PointedCopy g f) : g 0 ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h _ (finite_singleton 0).isBounded
  rw [he _ rfl,zero_add]
  exact ha

theorem LocalCopy.finite (h : LocalCopy g f) (hf : FLC (support f)) : FLC (support g) := by
  apply LocFinite.mono hf
  rintro z ⟨x,hx,y,hy,rfl⟩
  obtain ⟨a,ha⟩ := h _ ((finite_singleton y).insert x).isBounded
  have h1 := ha x (mem_insert _ _)
  have h2 := ha y (mem_insert_of_mem _ rfl)
  exact ⟨x+a,by rwa [mem_support,← h1],y+a,by rwa [mem_support,← h2],
    add_sub_add_right_eq_sub _ _ _⟩

theorem LocalCopy.bounded (h : LocalCopy g f) (hf : Limited f) : Limited g := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨B,fun x => ?_⟩
  obtain ⟨a,ha⟩ := h _ (finite_singleton x).isBounded
  rw [ha _ rfl]
  exact hB _

theorem move_act (p : Pol) (f : Config) (a x : Plane) :
    act p (move f a) x = act p f (x+a) := by
  rw [as_sum,as_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [move,add_right_comm x i a]

theorem act_congr_local (p : Pol) (x : Plane)
    (he : ∀ y ∈ (fun i => x+i) '' (↑p.support : Region), g y = f y) :
    act p g x = act p f x := by
  rw [as_sum,as_sum]
  exact Finset.sum_congr rfl fun i hi => congrArg _ (he _ ⟨i,hi,rfl⟩)

theorem LocalCopy.act_zero (h : LocalCopy g f) {p : Pol} (he : act p f = 0) :
    act p g = 0 := by
  funext x
  obtain ⟨a,ha⟩ := h _ (p.support.finite_toSet.image (fun i => x+i)).isBounded
  rw [act_congr_local (f := move f a) p x ha,move_act,he,Pi.zero_apply,Pi.zero_apply]

theorem AgreeLimit.operator (h : AgreeLimit l g F) (p : Pol) (x : Plane) :
    ∀ᶠ i in l, act p g x = act p (F i) x :=
  (h _ (p.support.finite_toSet.image (fun j => x+j)).isBounded).mono
    fun _ hi => act_congr_local p x hi

end PlanarTiling.Shift
