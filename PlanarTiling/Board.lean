import PlanarTiling.AlignedProduct

/-! Incidence constraints for a pointwise level-zero-or-one target.
At a test point x the candidates are exactly the sites of E in x-Ω.
They form a finite set even when the tile has a rough boundary. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Shift
open scoped Pointwise

structure Board where
  E : Region
  Ω : Region
  G : Config
  sites_local : LocFinite E
  tile_bound : Bornology.IsBounded Ω
  tile_point : Ω.Nonempty
  target : Binary G

namespace Board

variable (C : Board)

def allowed : AddSubgroup Plane where
  carrier := {d | Period C.E d ∧ Invariant C.G d}
  zero_mem' := ⟨by simp [Period],by simp [Invariant]⟩
  add_mem' := fun h k => ⟨h.1.add k.1,h.2.add k.2⟩
  neg_mem' := fun h => ⟨h.1.neg,h.2.neg⟩

def sites (x : Plane) : Finset Plane :=
  (C.sites_local _ ((finite_singleton x).isBounded.sub C.tile_bound)).toFinset

def row (x u : Plane) (t : ℝ) : Finset Plane :=
  (C.sites x).filter (fun a => areaMap u a = t)

def Meets (f : Weight) : Prop :=
  ∀ (x z : Plane), z ∈ C.allowed → ∑ a ∈ C.sites x, f (a+z) = (C.G x : ℝ)

def RowStable (u d : Plane) (f : Weight) : Prop :=
  ∀ x t z, z ∈ C.allowed →
    ∑ a ∈ C.row x u t, f (a+z+d) = ∑ a ∈ C.row x u t, f (a+z)

variable {C} {x a z u d : Plane} {B : Config} {t : ℝ}

theorem site_iff : a ∈ C.sites x ↔ a ∈ C.E ∧ x-a ∈ C.Ω := by
  rw [sites,Finite.mem_toFinset]
  constructor
  · rintro ⟨ha,b,hb,y,hy,rfl⟩
    rw [mem_singleton_iff] at hb
    subst b
    exact ⟨ha,by rwa [sub_sub_cancel]⟩
  · exact fun h => ⟨h.1,x,rfl,x-a,h.2,sub_sub_cancel _ _⟩

theorem row_iff : a ∈ C.row x u t ↔ a ∈ C.sites x ∧ areaMap u a = t :=
  Finset.mem_filter

theorem support_move (hs : support B ⊆ C.E) (hz : z ∈ C.allowed) :
    support (move B z) ⊆ C.E := fun a ha => (hz.1 a).mpr (hs ha)

theorem support_delta (hs : support B ⊆ C.E) (hz : z ∈ C.allowed) :
    support (act (delta z) B) ⊆ C.E := by
  intro a ha
  by_contra hn
  have he : B a = 0 := notMem_support.mp (fun h => hn (hs h))
  have hf : B (a+z) = 0 := notMem_support.mp (fun h => hn ((hz.1 a).mpr (hs h)))
  exact ha (by rw [delta_apply,he,hf,sub_self])

theorem support_piece (hs : support B ⊆ C.E) {s : Finset Plane} {w : Plane → Plane}
    (hw : ∀ j ∈ s, w j ∈ C.allowed) : support (Shift.piece B s w) ⊆ C.E := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty]
  | @insert j s hj ih =>
    rw [piece_insert _ _ hj]
    exact support_delta (ih fun k hk => hw k (Finset.mem_insert_of_mem hk))
      (hw j (Finset.mem_insert_self _ _))

theorem restrict_sites (hs : support B ⊆ C.E) (x : Plane) :
    support (fun a => B a * lamp C.Ω (x-a)) ⊆ (C.sites x : Region) := by
  intro a ha
  apply site_iff.mpr
  refine ⟨hs (left_ne_zero_of_mul ha),?_⟩
  rw [← lamp_support C.Ω]
  exact right_ne_zero_of_mul ha

theorem conv_sites (hs : support B ⊆ C.E) (x : Plane) :
    conv (lamp C.Ω) B x = ∑ a ∈ C.sites x, B a := by
  rw [conv,finsum_eq_sum_of_support_subset _ (restrict_sites hs x)]
  exact Finset.sum_congr rfl fun _ ha => by rw [lamp_on (site_iff.mp ha).2,mul_one]

theorem row_sites (hs : support B ⊆ C.E) (x u : Plane) (t : ℝ) :
    rowPart u (lamp C.Ω) B t x = ∑ a ∈ C.row x u t, B a := by
  rw [rowPart,fiberSum_restrict (restrict_sites hs x),row,Finset.sum_filter]
  refine Finset.sum_congr rfl fun _ ha => ?_
  rw [lamp_on (site_iff.mp ha).2,mul_one]

theorem meets_of_eq (hs : support B ⊆ C.E) (he : conv (lamp C.Ω) B = C.G) :
    C.Meets (realOf B) := by
  intro x z hz
  have h := conv_sites (support_move hs hz) x
  have h1 : conv (lamp C.Ω) (move B z) x = C.G x :=
    (conv_shift _ _ z x).trans (by rw [he,hz.2 x])
  rw [h] at h1
  simp only [realOf,← Int.cast_sum]
  exact congrArg Int.cast h1

end Board
end PlanarTiling.Average
