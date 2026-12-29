import PlanarTiling.Coherent

/-! The projection graph. Loops are allowed in the relation, since
they do not alter the equivalence classes of reachability. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

def Edge (Ω : Region) (S : Set ℝ) (x y : ℝ) := x ∈ S ∧ y ∈ S ∧ Touch Ω x y

def component (Ω : Region) (S : Set ℝ) (x : ℝ) : Set ℝ :=
  {y ∈ S | ReflTransGen (Edge Ω S) x y}

def Block (Ω : Region) (S T : Set ℝ) : Prop :=
  T ⊆ S ∧ ∀ x ∈ T, ∀ y ∈ S, Touch Ω x y → y ∈ T

theorem member_self (Ω : Region) (hx : x ∈ S) : x ∈ component Ω S x := ⟨hx,.refl⟩

theorem component_mono (h : S ⊆ T) (Ω : Region) (x : ℝ) :
    component Ω S x ⊆ component Ω T x := by
  rintro z ⟨hz,he⟩
  refine ⟨h hz,?_⟩
  induction he with
  | refl => exact .refl
  | tail _ ht ih => exact .tail (ih ht.1) ⟨h ht.1,h ht.2.1,ht.2.2⟩

theorem component_block (Ω : Region) (S : Set ℝ) (x : ℝ) :
    Block Ω S (component Ω S x) :=
  ⟨fun _ h => h.1,fun _ hx _ hy ht => ⟨hy,.tail hx.2 ⟨hx.1,hy,ht⟩⟩⟩

theorem component_back (hx : x ∈ S) (hy : y ∈ component Ω S x) :
    x ∈ component Ω S y := by
  refine ⟨hx,?_⟩
  have he := hy.2
  clear hy
  induction he with
  | refl => exact .refl
  | tail _ ht ih => exact .head ⟨ht.2.1,ht.1,ht.2.2.symm⟩ ih

theorem Block.contains (h : Block Ω S T) (hx : x ∈ T) :
    component Ω S x ⊆ T := by
  rintro y ⟨_,he⟩
  induction he with
  | refl => exact hx
  | tail _ ht ih => exact h.2 _ (ih ht.1) _ ht.2.1 ht.2.2

theorem component_eq (hx : x ∈ S) (hy : y ∈ component Ω S x) :
    component Ω S y = component Ω S x :=
  Subset.antisymm ((component_block _ _ _).contains hy)
    ((component_block _ _ _).contains (component_back hx hy))

theorem Edge.in_component (h : Edge Ω S x y) : y ∈ component Ω S x :=
  ⟨h.2.1,.single h⟩

theorem Block.complement (h : Block Ω S T) : Block Ω S (S \ T) := by
  refine ⟨diff_subset,fun x hx y hy ht => ⟨hy,fun he => hx.2 ?_⟩⟩
  exact h.2 y he x hx.1 ht.symm

theorem Block.inter (h : Block Ω S T) (g : Block Ω S U) : Block Ω S (T ∩ U) :=
  ⟨fun _ hx => h.1 hx.1,fun x hx y hy ht => ⟨h.2 x hx.1 y hy ht,g.2 x hx.2 y hy ht⟩⟩

end PlanarTiling.Project
