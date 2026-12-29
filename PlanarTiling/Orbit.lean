import PlanarTiling.Rank
import Mathlib.Topology.Baire.Lemmas

/-! The finite-dimensional recurrence argument in Section 11.
A single power excludes relatively dense zeros for any nontrivial
scalar observation. Only finite-dimensional linear algebra is needed. -/

noncomputable section
open Set Module
namespace PlanarTiling.Orbit
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def steps (T : V ≃ₗ[K] V) : Submodule K (Module.End K V) :=
  Submodule.span K (range fun i : ℤ => (T ^ i).toLinearMap)

theorem thin (T : V ≃ₗ[K] V) :
    ∃ d : ℕ, 0 < d ∧ ∀ q : ℕ, 0 < q → steps ((T ^ d) ^ q) = steps (T ^ d) := by
  classical
  have h : ∃ k : ℕ, ∃ d : ℕ, 0 < d ∧ finrank K (steps (T^d)) = k :=
    ⟨_,1,by decide,rfl⟩
  obtain ⟨d,hd,he⟩ := Nat.find_spec h
  refine ⟨d,hd,?_⟩
  intro q hq
  have hl : steps ((T ^ d) ^ q) ≤ steps (T ^ d) := by
    apply Submodule.span_mono
    rintro _ ⟨z,rfl⟩
    refine ⟨(q:ℤ)*z,?_⟩
    dsimp only
    rw [zpow_mul,zpow_natCast]
  apply Submodule.eq_of_le_of_finrank_eq hl
  refine le_antisymm (Submodule.finrank_mono hl) ?_
  rw [he]
  exact Nat.find_min' h ⟨d*q,Nat.mul_pos hd hq,by rw [pow_mul]⟩

def FiniteCover (S : Set V) (H : Set (Submodule K V)) (d : ℕ) : Prop :=
  ∃ A : Set (Submodule K V), A.Finite ∧ (∀ x ∈ S, ∃ W ∈ A, x ∈ W) ∧
    ∀ W ∈ A, finrank K W ≤ d ∧ ∃ U ∈ H, W ≤ U

theorem finite_orbit (T : V ≃ₗ[K] V) (S : Set V) (hs : S.Nonempty)
    (ht : ∀ n : ℕ, ∀ x ∈ S, (T^n) x ∈ S)
    (H : Set (Submodule K V)) (hf : H.Finite)
    (hc : ∀ x ∈ S, ∃ U ∈ H, x ∈ U) :
    ∃ W : Submodule K V, (∃ z ∈ S, z ∈ W) ∧ (∃ U ∈ H, W ≤ U) ∧
      ∃ q : ℕ, 0 < q ∧ ∀ x, x ∈ W ↔ (T^q) x ∈ W := by
  classical
  have ex : ∃ d, FiniteCover S H d :=
    ⟨finrank K V,H,hf,hc,fun U hU => ⟨U.finrank_le,U,hU,le_rfl⟩⟩
  let d := Nat.find ex
  obtain ⟨A,hA,hcov,hbd⟩ := Nat.find_spec ex
  let B := {W : Submodule K V | W ∈ A ∧ ∃ z ∈ S, z ∈ W}
  have hb : B.Finite := hA.subset fun _ hw => hw.1
  have cb (x : V) (hx : x ∈ S) : ∃ W ∈ B, x ∈ W := by
    obtain ⟨W,hw,hxw⟩ := hcov x hx
    exact ⟨W,⟨hw,x,hx,hxw⟩,hxw⟩
  let R := fun (n : ℕ) (W : Submodule K V) => W.map (T^n).toLinearMap
  have hgood : ∃ W ∈ B, ∀ n : ℕ, R n W ∈ B := by
    by_contra! bad
    choose! n hn using bad
    let Z (W U : Submodule K V) := W ⊓ U.comap (T ^ (n W)).toLinearMap
    have hlt (W : Submodule K V) (hw : W ∈ B) (U : Submodule K V) (hu : U ∈ B) :
        finrank K (Z W U) < d := by
      have h₁ : finrank K W ≤ d := (hbd W hw.1).1
      by_contra! he
      have h₂ : Z W U ≤ W := inf_le_left
      have hz : Z W U = W := Submodule.eq_of_le_of_finrank_eq h₂
        (le_antisymm (Submodule.finrank_mono h₂) (h₁.trans he))
      have hm : R (n W) W ≤ U := by
        apply Submodule.map_le_iff_le_comap.mpr
        exact (show W ≤ Z W U from hz.ge).trans inf_le_right
      have hr : finrank K W = finrank K (R (n W) W) :=
        (LinearEquiv.submoduleMap (T ^ (n W)) W).finrank_eq
      have hu' : R (n W) W = U := by
        apply Submodule.eq_of_le_of_finrank_eq hm
        apply le_antisymm (Submodule.finrank_mono hm)
        rw [← hr,← hz]
        exact (hbd U hu.1).1.trans he
      exact hn W hw (hu' ▸ hu)
    obtain ⟨x,hx⟩ := hs
    obtain ⟨W,hw,_⟩ := cb x hx
    have hd : 0 < d := (Nat.zero_le _).trans_lt (hlt W hw W hw)
    apply Nat.find_min ex (show d-1 < d by omega)
    refine ⟨⋃ W ∈ B, Z W '' B,hb.biUnion fun W _ => hb.image (Z W),?_,?_⟩
    · intro y hy
      obtain ⟨L,hL,hyL⟩ := cb y hy
      obtain ⟨U,hU,hyU⟩ := cb _ (ht (n L) y hy)
      exact ⟨Z L U,mem_iUnion₂.mpr ⟨L,hL,U,hU,rfl⟩,hyL,hyU⟩
    · intro C hC
      obtain ⟨L,hL,U,hU,rfl⟩ := mem_iUnion₂.mp hC
      obtain ⟨Y,hY,hLY⟩ := (hbd L hL.1).2
      exact ⟨Nat.le_sub_one_of_lt (hlt L hL U hU),Y,hY,le_trans inf_le_left hLY⟩
  obtain ⟨W,hw,hr⟩ := hgood
  refine ⟨W,hw.2,(hbd W hw.1).2,?_⟩
  obtain ⟨m,_,n,_,hne,he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun n : ℕ => R n W) (fun n _ => hr n) hb
  have hp (m n : ℕ) (hmn : m < n) (he : R m W = R n W) :
      ∃ q : ℕ, 0 < q ∧ ∀ x, x ∈ W ↔ (T^q) x ∈ W := by
    refine ⟨n-m,by omega,?_⟩
    intro x
    have hm (z : V) (p : ℕ) : (T^p) z ∈ R p W ↔ z ∈ W := by
      constructor
      · rintro ⟨y,hy,hey⟩
        exact (T^p).injective hey ▸ hy
      · exact fun h => ⟨z,h,rfl⟩
    rw [← hm x n,← he,show (T^n) x = (T^m) ((T^(n-m)) x) by
      rw [← LinearEquiv.mul_apply,← pow_add,Nat.add_sub_of_le hmn.le],hm]
  exact hne.lt_or_gt.elim (fun h => hp m n h he) (fun h => hp n m h he.symm)

omit [FiniteDimensional K V] in
theorem stable_step (R : V ≃ₗ[K] V) (W : Submodule K V) (q : ℕ)
    (hr : steps (R^q) = steps R) (hc : ∀ x, x ∈ W ↔ (R^q) x ∈ W)
    (x : V) (hx : x ∈ W) (z : ℤ) : (R^z) x ∈ W := by
  have he (k : ℤ) : ((R^q)^k) x ∈ W := by
    induction k using Int.induction_on with
    | zero => rw [zpow_zero]; exact hx
    | succ i ih =>
      rw [add_comm,zpow_add,zpow_one,LinearEquiv.mul_apply]
      exact (hc _).mp ih
    | pred i ih =>
      apply (hc _).mpr
      rw [← LinearEquiv.mul_apply,show (R^q)*((R^q)^((-(i:ℤ))-1)) = (R^q)^(-(i:ℤ)) by
        have h := zpow_add (R^q) 1 ((-(i:ℤ))-1)
        rw [zpow_one,show (1:ℤ)+((-(i:ℤ))-1) = -(i:ℤ) by omega] at h
        exact h.symm]
      exact ih
  have hm : (R^z).toLinearMap ∈ steps (R^q) := by
    rw [hr]
    exact Submodule.subset_span ⟨z,rfl⟩
  have h : ∀ f ∈ steps (R^q), f x ∈ W := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨k,rfl⟩ := h
      exact he k
    | zero => exact W.zero_mem
    | add f g _ _ h₁ h₂ => exact W.add_mem h₁ h₂
    | smul c f _ h => exact W.smul_mem c h
  exact h _ hm

theorem syndetic_zeros (T : V ≃ₗ[K] V) :
    ∃ d : ℕ, 0 < d ∧ ∀ (x : V) (ℓ : V →ₗ[K] K) (I : Finset ℤ),
      (∀ n : ℤ, ∃ i ∈ I, ℓ (((T^d)^(n+i)) x) = 0) →
      ∀ n : ℤ, ℓ (((T^d)^n) x) = 0 := by
  obtain ⟨d,hd,hd'⟩ := thin T
  refine ⟨d,hd,?_⟩
  intro x ℓ I hz
  let R := T^d
  let H := fun i : ℤ => LinearMap.ker (ℓ.comp (R^i).toLinearMap)
  let S := range fun n : ℤ => (R^n) x
  have ht (m : ℕ) (y : V) (hy : y ∈ S) : (R^m) y ∈ S := by
    obtain ⟨k,rfl⟩ := hy
    exact ⟨(m:ℤ)+k,by dsimp only; rw [zpow_add,zpow_natCast,LinearEquiv.mul_apply]⟩
  have hb (y : V) (hy : y ∈ S) : ∃ U ∈ H '' I, y ∈ U := by
    obtain ⟨n,rfl⟩ := hy
    obtain ⟨i,hi,hi'⟩ := hz n
    refine ⟨H i,⟨i,hi,rfl⟩,?_⟩
    change ℓ ((R^i) ((R^n) x)) = 0
    rw [← LinearEquiv.mul_apply,← zpow_add,add_comm]
    exact hi'
  obtain ⟨W,⟨_,⟨k,rfl⟩,hk⟩,⟨_,⟨i,_,rfl⟩,hW⟩,q,hq,hc⟩ :=
    finite_orbit R S (Set.range_nonempty _) ht _ (I.finite_toSet.image H) hb
  intro n
  have hw := stable_step R W q (hd' q hq) hc _ hk (n-i-k)
  rw [← LinearEquiv.mul_apply,← zpow_add,sub_add_cancel] at hw
  have h' := hW hw
  change ℓ ((R^i) ((R^(n-i)) x)) = 0 at h'
  rw [← LinearEquiv.mul_apply,← zpow_add,add_comm,sub_add_cancel] at h'
  exact h'

omit [FiniteDimensional K V] in
theorem realization {X ι : Type} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [Countable ι] (T : V ≃ₗ[K] V) (d : ℕ)
    (hz : ∀ (x : V) (ℓ : V →ₗ[K] K) (I : Finset ℤ),
      (∀ n : ℤ, ∃ i ∈ I, ℓ (((T^d)^(n+i)) x) = 0) →
      ∀ n : ℤ, ℓ (((T^d)^n) x) = 0) :
    ∀ (x : V) (O : ι → Set X) (S : ℤ → Set X) (L : ι → V →ₗ[K] K),
      (∀ i, IsOpen (O i)) →
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ I : Finset ℤ, ∀ n : ℤ,
          ∃ j ∈ I, ∃ y ∈ S (n+j), y ∈ U) →
      (∀ i n y, y ∈ S n → (y ∈ O i ↔ L i (((T^d)^n) x) ≠ 0)) →
      ∃ y : X, ∀ i : ι, (O i).Nonempty → y ∈ O i := by
  intro x O S L ho hr h
  let J := {i : ι // (O i).Nonempty}
  have hdense (i : J) : Dense (O i.val) := by
    apply dense_iff_inter_open.mpr
    intro U hu hne
    by_contra hn
    obtain ⟨I,hI⟩ := hr U hu hne
    have hzero : ∀ n : ℤ, L i.val (((T^d)^n) x) = 0 := by
      apply hz x (L i.val) I
      intro n
      obtain ⟨j,hj,y,hy,hyU⟩ := hI n
      refine ⟨j,hj,?_⟩
      by_contra hz'
      have hyo := (h i.val _ y hy).2 hz'
      exact hn ⟨y,hyU,hyo⟩
    obtain ⟨_,hJ⟩ := hr _ (ho i.val) i.property
    obtain ⟨j,_,y,hy,hyO⟩ := hJ 0
    exact ((h i.val _ y hy).1 hyO) (hzero _)
  obtain ⟨y,hy⟩ := (dense_iInter_of_isOpen (f := fun i : J => O i.val)
    (fun i => ho i.val) hdense).nonempty
  exact ⟨y,fun i hi => mem_iInter.mp hy (⟨i,hi⟩ : J)⟩

end PlanarTiling.Orbit
