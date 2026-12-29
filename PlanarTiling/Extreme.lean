import PlanarTiling.Differences
import PlanarTiling.Plane

/-! A nonzero function of bounded support admits no finite nontrivial
translation relation. Use a generic projection and test near a supremum. -/
noncomputable section
namespace PlanarTiling.Shift
open Set AddMonoidAlgebra Filter Topology

theorem projection (s : Finset Plane) :
    ∃ L : Plane →+ ℝ, Continuous L ∧ InjOn L (s : Region) := by
  classical
  let bad := (s ×ˢ s).image (fun p => (p.2.1-p.1.1)/(p.1.2-p.2.2))
  obtain ⟨t,ht⟩ := infinite_univ.exists_notMem_finset bad
  let L : Plane →+ ℝ :=
    { toFun := fun p => p.1+t*p.2
      map_zero' := by simp
      map_add' := by intro p q; simp only [Prod.fst_add,Prod.snd_add]; ring }
  refine ⟨L,continuous_fst.add (continuous_const.mul continuous_snd),?_⟩
  intro a ha b hb e
  change a.1 + t*a.2 = b.1 + t*b.2 at e
  by_cases he : a.2 = b.2
  · rw [he] at e
    exact Prod.ext (add_right_cancel e) he
  exfalso
  apply ht.2
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,
    (div_eq_iff (sub_ne_zero.mpr he)).mpr (by linarith only [e])⟩

variable {G : Type*} [AddCommGroup G]

theorem as_mask (p : RingOf ℤ G) :
    mask ℤ p.support (fun i => p i) id = p := by
  simp only [mask,Int.cast_id,id_eq]
  exact AddMonoidAlgebra.sum_single p

theorem as_sum (p : RingOf ℤ G) (f : G → ℤ) (x : G) :
    act p f x = ∑ g ∈ p.support, p g * f (x+g) := by
  have e := mask_apply p.support (fun i => p i) id (R := ℤ) f x
  simpa only [as_mask,Int.cast_id,id_eq] using e

theorem first_term (s : Finset Plane) (hne : s.Nonempty) {S : Region}
    (hb : Bornology.IsBounded S) (hp : S.Nonempty) :
    ∃ a ∈ s, ∃ x : Plane, x+a ∈ S ∧ ∀ b ∈ s, b ≠ a → x+b ∉ S := by
  classical
  obtain ⟨L,hL,hi⟩ := projection s
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image L hne
  obtain ⟨M,hM⟩ := hb.isCompact_closure.bddAbove_image hL.continuousOn
  have hsup : BddAbove (L '' S) := ⟨M,fun _ hy => hM (image_mono subset_closure hy)⟩
  let T := sSup (L '' S)
  have ht : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), ∀ b : ↥s, b.val ≠ a → e < L b.val-L a := by
    rw [eventually_all]
    intro b
    by_cases he : b.val = a
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hlt : 0 < L b.val-L a := sub_pos.mpr (lt_of_le_of_ne (hmin _ b.property)
      (fun h => he (hi b.property ha h.symm)))
    have hh : ∀ᶠ e : ℝ in 𝓝[>] 0, e < L b.val-L a := nhdsWithin_le_nhds (gt_mem_nhds hlt)
    exact hh.mono fun _ hy _ => hy
  obtain ⟨e,he,hε⟩ := (ht.and (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin)).exists
  obtain ⟨_,⟨y,hy,rfl⟩,hY⟩ := exists_lt_of_lt_csSup (hp.image L)
    (show T-e < T from sub_lt_self _ hε)
  refine ⟨a,ha,y-a,by rwa [sub_add_cancel],?_⟩
  intro b hb' hba hz
  have hle : L (y-a+b) ≤ T := le_csSup hsup ⟨_,hz,rfl⟩
  rw [map_add,map_sub] at hle
  linarith only [hle,hY,he ⟨b,hb'⟩ hba]

theorem free_translate {f : Plane → ℤ} (hb : Bornology.IsBounded (Function.support f))
    (hf : f ≠ 0) {p : RingOf ℤ Plane} (h : act p f = 0) : p = 0 := by
  classical
  by_contra hn
  obtain ⟨a,ha,x,hx,hz⟩ := first_term p.support (Finsupp.support_nonempty_iff.mpr hn)
    hb (Function.support_nonempty_iff.mpr hf)
  have e := congrFun h x
  rw [as_sum,Finset.sum_eq_single_of_mem a ha,Pi.zero_apply] at e
  · exact (mul_ne_zero (Finsupp.mem_support_iff.mp ha) hx) e
  · intro b he hne
    exact mul_eq_zero_of_right _ (not_ne_iff.mp (hz b he hne))

end PlanarTiling.Shift
