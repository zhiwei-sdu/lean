import PlanarTiling.Quotient

/-! Finite signed point measures. A zero convolution with a measure of
nonzero mass forces every additive label to have zero signed mass.
Consequently one may test against any real function of the label. -/
noncomputable section
namespace PlanarTiling.Corner
open Set Mixed

variable {G : Type} [AddCommGroup G]

def mass : GR G →ₐ[ℤ] ℝ :=
  AddMonoidAlgebra.lift ℤ G ℝ (1 : Multiplicative G →* ℝ)

def test (F : G → ℝ) : GR G →+ ℝ :=
  AddMonoidAlgebra.liftNC (Int.castRingHom ℝ).toAddMonoidHom
    (fun g : Multiplicative G => F g.toAdd)

theorem mass_single (g : G) (k : ℤ) :
    mass (AddMonoidAlgebra.single g k) = (k:ℝ) := by
  rw [mass,AddMonoidAlgebra.lift_single]
  simp

theorem test_single (F : G → ℝ) (g : G) (k : ℤ) :
    test F (AddMonoidAlgebra.single g k) = (k:ℝ) * F g := by
  rw [test,AddMonoidAlgebra.liftNC_single]
  rfl

theorem atomic_sum {s : Set G} (hs : s.Finite) :
    atomic hs = ∑ g ∈ hs.toFinset, AddMonoidAlgebra.single g 1 := by
  classical
  apply AddMonoidAlgebra.ext
  intro g
  rw [at_sum]
  change bit (g ∈ s) = _
  by_cases h : g ∈ s
  · rw [bit_yes h,Finset.sum_eq_single_of_mem g (hs.mem_toFinset.mpr h)]
    · simp
    intro x _ hne
    simp [hne]
  · rw [bit_no h]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ g := fun eq => h (eq ▸ hs.mem_toFinset.mp hx)
    simp [hne]

theorem mass_atomic {s : Set G} (hs : s.Finite) (h : s.Nonempty) :
    mass (atomic hs) ≠ 0 := by
  classical
  rw [atomic_sum,map_sum]
  obtain ⟨x,hx⟩ := h
  have hp : 0 < hs.toFinset.card := Finset.card_pos.mpr ⟨x,hs.mem_toFinset.mpr hx⟩
  simp [mass_single,hp.ne']

theorem expand (b : GR G) :
    ∑ g ∈ b.support, AddMonoidAlgebra.single g (b g) = b :=
  Finsupp.sum_single b

theorem test_part (f : G →+ ℝ) (φ : ℝ → ℝ) (z : ℝ) (b : GR G) :
    test (fun g => φ (f g)) (part f b z) = mass (part f b z) * φ z := by
  let a := part f b z
  change test _ a = mass a * _
  rw [← expand a,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g hg
  have e : f g = z := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hg) (by rw [show a = part f b z from rfl, part_at,if_neg h])
  rw [test_single,mass_single,e]

theorem annihilated_test (f : G →+ ℝ) (φ : ℝ → ℝ) {a b : GR G}
    (ha : mass a ≠ 0) (hab : a*b = 0) :
    test (fun g => φ (f g)) b = 0 := by
  classical
  rw [← sum_part f b,map_sum]
  apply Finset.sum_eq_zero
  intro z _
  have e := congrArg mass (separate f hab z)
  rw [map_mul,map_zero] at e
  rw [test_part, (mul_eq_zero.mp e).resolve_left ha,zero_mul]

theorem descend {u v : Plane} (f : Plane →+ ℝ) (hu : f u = 0) (hv : f v = 0) :
    ∃ g : Tor u v →+ ℝ, ∀ x, g (proj u v x) = f x := by
  have h : spanL u v ≤ f.ker := by
    rintro _ ⟨a,b,rfl⟩
    simp only [AddMonoidHom.mem_ker,map_add,map_zsmul,hu,hv,smul_zero,zero_add]
  exact ⟨QuotientAddGroup.lift _ f h,fun _ => rfl⟩

def diff (F : Plane → ℝ) (i : RectIndex) :=
  F (xl i,yl i) - F (xr i,yl i) - F (xl i,yr i) + F (xr i,yr i)

theorem test_four {u v : Plane} (f : Plane →+ ℝ) (g : Tor u v →+ ℝ)
    (hg : ∀ x, g (proj u v x) = f x) (φ : ℝ → ℝ) (i : RectIndex) :
    test (fun x => φ (g x)) (four u v i) = diff (fun x => φ (f x)) i := by
  simp only [four,diff,map_add,map_sub,atom,test_single,hg,Int.cast_one,one_mul]

theorem test_corners {Λ : Region} (hc : Covers starTile Λ)
    {u v : Plane} (hd : det u v ≠ 0) (hu : Period Λ u) (hv : Period Λ v)
    (f : Plane →+ ℝ) (hfu : f u = 0) (hfv : f v = 0) (φ : ℝ → ℝ) :
    ∑ i : RectIndex, diff (fun x => φ (f x)) i = 0 := by
  obtain ⟨g,hg⟩ := descend f hfu hfv
  have hs := projected_finite star_admissible hc hd hu hv
  obtain ⟨_,w,⟨hw,_⟩,_⟩ := hc.2.exists
  have m := mass_atomic hs (Set.Nonempty.image _ ⟨w,hw⟩)
  have h := annihilated_test g φ m (projected_balance hc hu hv hs)
  rw [signedCorners,map_sum] at h
  exact (Finset.sum_congr rfl fun i _ => (test_four f g hg φ i).symm).trans h

end PlanarTiling.Corner
