import PlanarTiling.CompactEndpoints

/-! # Signed corners for the new geometry

The corner identity applies to arbitrary complements of paperTile.
We keep a pair of cancelling points for each empty interval.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set Mixed
open Corner (Tor proj GR spanL atomic atom translated projected_finite
  at_sum separate part descend test test_single mass_atomic annihilated_test)
variable {Λ : Region} {u v : Plane}

theorem rect_sizes (i : RectIndex) : xl i ≤ xr i ∧ yl i ≤ yr i := by
  obtain ⟨⟨t,n⟩,j⟩ := i
  refine ⟨?_,(column_heights t n j).2.1⟩
  have h := alpha_range
  cases t <;> simp [xl,xr,leftX,rightX] <;> linarith

theorem rect_partition (x : Plane) :
    (∑ i : RectIndex, bit (x ∈ rect i)) = bit (x ∈ paperTile) := by
  classical
  by_cases h : x ∈ paperTile
  · obtain ⟨i,hi⟩ := (rect_exists x).mp h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),bit_yes hi,bit_yes h]
    exact fun j _ hne => bit_no (fun hj => hne (rect_unique hj hi))
  · rw [bit_no h]
    exact Finset.sum_eq_zero fun i _ => bit_no (fun hi => h ((rect_exists x).mpr ⟨i,hi⟩))

theorem paper_corners {Λ : Region} (hc : Covers paperTile Λ) (x : Plane) :
    (∑ i : RectIndex, corners (fun v => bit (v ∈ Λ)) x (xl i) (xr i) (yl i) (yr i)) = 0 :=
  balance paper_admissible geometry.1 hc xl xr yl yr
    (fun i => (rect_sizes i).1) (fun i => (rect_sizes i).2) rect_partition x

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

theorem projected_balance (hc : Covers paperTile Λ) (hu : Period Λ u) (hv : Period Λ v)
    (hs : (proj u v '' Λ).Finite) : atomic hs * signedCorners u v = 0 := by
  exact annihilate (atomic hs) (four u v) (proj u v)
    (QuotientAddGroup.mk'_surjective (spanL u v))
    (fun x i => corners (fun w => bit (w ∈ Λ)) x (xl i) (xr i) (yl i) (yr i))
    (four_eval hu hv hs) (paper_corners hc)

theorem separated_corners (hc : Covers paperTile Λ)
    (hd : det u v ≠ 0) (hu : Period Λ u) (hv : Period Λ v)
    (f : Tor u v →+ ℝ) (z : ℝ) :
    atomic (projected_finite paper_admissible hc hd hu hv) *
      part f (signedCorners u v) z = 0 :=
  separate f (projected_balance hc hu hv _) z

/-- If a labeled component consists of a single signed pair of atoms,
their displacement is a period of the original point set. -/
theorem pair_period (hc : Covers paperTile Λ)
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

def diff (F : Plane → ℝ) (i : RectIndex) :=
  F (xl i,yl i) - F (xr i,yl i) - F (xl i,yr i) + F (xr i,yr i)

theorem test_four {u v : Plane} (f : Plane →+ ℝ) (g : Tor u v →+ ℝ)
    (hg : ∀ x, g (proj u v x) = f x) (φ : ℝ → ℝ) (i : RectIndex) :
    test (fun x => φ (g x)) (four u v i) = diff (fun x => φ (f x)) i := by
  simp only [four,diff,map_add,map_sub,atom,test_single,hg,Int.cast_one,one_mul]

theorem test_corners {Λ : Region} (hc : Covers paperTile Λ)
    {u v : Plane} (hd : det u v ≠ 0) (hu : Period Λ u) (hv : Period Λ v)
    (f : Plane →+ ℝ) (hfu : f u = 0) (hfv : f v = 0) (φ : ℝ → ℝ) :
    ∑ i : RectIndex, diff (fun x => φ (f x)) i = 0 := by
  obtain ⟨g,hg⟩ := descend f hfu hfv
  have hs := projected_finite paper_admissible hc hd hu hv
  obtain ⟨_,w,⟨hw,_⟩,_⟩ := hc.2.exists
  have m := mass_atomic hs (Set.Nonempty.image _ ⟨w,hw⟩)
  have h := annihilated_test g φ m (projected_balance hc hu hv hs)
  rw [signedCorners,map_sum] at h
  exact (Finset.sum_congr rfl fun i _ => (test_four f g hg φ i).symm).trans h

end PlanarTiling.CompactMasks
