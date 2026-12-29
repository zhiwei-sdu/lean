import PlanarTiling.CornerAlgebra
import PlanarTiling.StarCorners
import PlanarTiling.Fundamental

/-! Project the actual pointwise corner equation onto any full period
lattice. The conclusion is a finite group algebra identity in each fiber
of every additive real-valued label on the quotient. -/

noncomputable section
open Set
namespace PlanarTiling.Corner
open Mixed

def spanL (u v : Plane) : AddSubgroup Plane where
  carrier := lattice u v
  zero_mem' := ⟨0,0,by simp⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by simp [add_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by simp only [add_zsmul]; ac_rfl⟩

abbrev Tor (u v : Plane) := Plane ⧸ spanL u v
def proj (u v : Plane) : Plane →+ Tor u v := QuotientAddGroup.mk' (spanL u v)

variable {u v : Plane} {Λ Ω : Region}

theorem lattice_period (hu : Period Λ u) (hv : Period Λ v)
    {a b : Plane} (hab : proj u v a = proj u v b) : a ∈ Λ ↔ b ∈ Λ := by
  have h : -a+b ∈ spanL u v := QuotientAddGroup.eq.mp hab
  obtain ⟨m,n,h⟩ := h
  have e := ((hu.int_mul m).add (hv.int_mul n)) a
  rwa [← h,add_neg_cancel_left] at e

theorem projected_finite (ha : Admissible Ω) (hc : Covers Ω Λ)
    (hd : det u v ≠ 0) (hu : Period Λ u) (hv : Period Λ v) :
    (proj u v '' Λ).Finite := by
  apply ((centers_finite ha hc (domain_bdd u v)).image (proj u v)).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,m,n,h⟩ := domain_rep hd hu hv hx
  refine ⟨y,hy,QuotientAddGroup.eq.mpr ?_⟩
  exact ⟨m,n,by rw [← h]; abel⟩

def atomic {G : Type} [AddCommGroup G] {s : Set G} (hs : s.Finite) : GR G :=
  Finsupp.onFinset hs.toFinset (fun g => bit (g ∈ s)) (by
    intro g hg
    exact hs.mem_toFinset.mpr (by by_contra h; exact hg (bit_no h)))

theorem atomic_at (hu : Period Λ u) (hv : Period Λ v)
    (hs : (proj u v '' Λ).Finite) (x : Plane) :
    atomic hs (proj u v x) = bit (x ∈ Λ) := by
  change bit (proj u v x ∈ proj u v '' Λ) = _
  have e : proj u v x ∈ proj u v '' Λ ↔ x ∈ Λ := by
    refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,h⟩
    exact (lattice_period hu hv h).mp hy
  rw [e]

def atom (u v y : Plane) : GR (Tor u v) := AddMonoidAlgebra.single (proj u v y) 1

theorem translated (hu : Period Λ u) (hv : Period Λ v)
    (hs : (proj u v '' Λ).Finite) (x y : Plane) :
    (atomic hs * atom u v y) (proj u v x) = bit (x-y ∈ Λ) := by
  rw [atom,AddMonoidAlgebra.mul_single_apply,mul_one,← sub_eq_add_neg,← map_sub,
    atomic_at hu hv]

def four (u v : Plane) (i : RectIndex) : GR (Tor u v) :=
  atom u v (xl i,yl i) - atom u v (xr i,yl i) -
  atom u v (xl i,yr i) + atom u v (xr i,yr i)

def signedCorners (u v : Plane) : GR (Tor u v) := ∑ i : RectIndex, four u v i

private theorem at_four {G : Type} [AddCommGroup G] (a b c d : GR G) (g : G) :
    (a-b-c+d) g = a g - b g - c g + d g := rfl

theorem four_eval (hu : Period Λ u) (hv : Period Λ v)
    (hs : (proj u v '' Λ).Finite) (x : Plane) (i : RectIndex) :
    (atomic hs * four u v i) (proj u v x) =
      corners (fun w => bit (w ∈ Λ)) x (xl i) (xr i) (yl i) (yr i) := by
  rw [four,mul_add,mul_sub,mul_sub,at_four]
  simp only [translated hu hv hs,corners]

private theorem annihilate {G ι : Type} [AddCommGroup G] [Fintype ι]
    (a : GR G) (b : ι → GR G) (p : Plane → G) (hp : Function.Surjective p)
    (E : Plane → ι → ℤ) (he : ∀ x i, (a * b i) (p x) = E x i)
    (hz : ∀ x, ∑ i, E x i = 0) : a * (∑ i, b i) = 0 := by
  apply AddMonoidAlgebra.ext
  intro g
  obtain ⟨x,rfl⟩ := hp g
  rw [Finset.mul_sum,at_sum]
  change (∑ i, (a * b i) (p x)) = (0:ℤ)
  exact (Finset.sum_congr rfl (fun i _ => he x i)).trans (hz x)

theorem projected_balance (hc : Covers starTile Λ) (hu : Period Λ u) (hv : Period Λ v)
    (hs : (proj u v '' Λ).Finite) : atomic hs * signedCorners u v = 0 := by
  exact annihilate (atomic hs) (four u v) (proj u v)
    (QuotientAddGroup.mk'_surjective (spanL u v))
    (fun x i => corners (fun w => bit (w ∈ Λ)) x (xl i) (xr i) (yl i) (yr i))
    (four_eval hu hv hs) (star_corners hc)

theorem separated_corners (hc : Covers starTile Λ)
    (hd : det u v ≠ 0) (hu : Period Λ u) (hv : Period Λ v)
    (f : Tor u v →+ ℝ) (z : ℝ) :
    atomic (projected_finite star_admissible hc hd hu hv) *
      part f (signedCorners u v) z = 0 :=
  separate f (projected_balance hc hu hv _) z

/-- If a labeled component consists of a single signed pair of atoms,
their displacement is a period of the original point set. -/
theorem pair_period (hc : Covers starTile Λ)
    (hd : det u v ≠ 0) (hu : Period Λ u) (hv : Period Λ v)
    (f : Tor u v →+ ℝ) (z : ℝ) (p q : Plane)
    (hp : part f (signedCorners u v) z = atom u v p - atom u v q) :
    Period Λ (q-p) := by
  have h := separated_corners hc hd hu hv f z
  rw [hp,mul_sub,sub_eq_zero] at h
  intro x
  have eq := congrArg (fun a : GR (Tor u v) => a (proj u v (x+q))) h
  dsimp only at eq
  rw [translated hu hv, translated hu hv,add_sub_cancel_right,add_sub_assoc] at eq
  constructor
  · intro h1
    by_contra h2
    rw [bit_yes h1,bit_no h2] at eq
    contradiction
  · intro h1
    by_contra h2
    rw [bit_yes h1,bit_no h2] at eq
    contradiction

end PlanarTiling.Corner
