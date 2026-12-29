import PlanarTiling.RecoverSlot

/-! Separation of arbitrary bounded coefficients at comparable scales.
Induct on the number of slots, then on the coefficient dimension of
the distinguished slot. No lower bound on the coefficients is imposed. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y r : A} {D : Derivation ℂ A A}
    {s : ℕ → Plane} {E : Submodule ℂ A} {u : ℕ → E}
variable {θ : SeqR} {c₀ : ℕ → A}
variable {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → A}

def Apart (θ : SeqR) (S : Finset I) (x : I → ℕ → Plane) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ k : ℕ, 0 < k ∧ (θ^k) =O[L] (fun n => x i n - x j n)

theorem comparable [IsDomain A] (hd : Scale θ) (ht : Detects X Y)
    (hx : ∀ i ∈ S, x i =O[L] θ) (ha : Apart θ S x)
    (hc : ∀ i ∈ S, Ctrl 1 (C i)) (hz : Cancels θ X Y S x C) :
    ∀ i ∈ S, FlatAt θ (C i) := by
  classical
  induction S using Finset.induction_on generalizing C with
  | empty => simp
  | @insert i S hi ih =>
    have hm (j : I) (hj : j ∈ S) : j ∈ insert i S := Finset.mem_insert_of_mem hj
    have h₀ : i ∈ insert i S := Finset.mem_insert_self _ _
    have hb : Apart θ S x := fun j hj l hl => ha j (hm _ hj) l (hm _ hl)
    have hh (m : ℕ) (C : I → ℕ → A) (hc : ∀ j ∈ insert i S, Ctrl 1 (C j))
        (hz : Cancels θ X Y (insert i S) x C)
        (E : Submodule ℂ A) [FiniteDimensional ℂ E] (hE : finrank ℂ E = m)
        (hC : ∀ n, C i n ∈ E) : ∀ j ∈ insert i S, FlatAt θ (C j) := by
      induction m using Nat.strong_induction_on generalizing C E with
      | h m step =>
        suffices ho : ∀ j ∈ S, FlatAt θ (C j) by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hz.recover hd hi hx (hc _ h₀) ho
          exact ho _ hj
        by_cases he : E = ⊥
        · have hzero (n : ℕ) : C i n = 0 := (he ▸ hC n : C i n ∈ (⊥ : Submodule ℂ A))
          apply ih (fun j hj => hx j (hm _ hj)) hb (fun j hj => hc j (hm _ hj))
          intro J
          simpa only [Finset.sum_insert hi,hzero,zero_mul,zero_add] using hz J
        obtain ⟨r,hr,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
        intro j hj
        have hj' := hm j hj
        have hn : j ≠ i := by rintro rfl; exact hi hj
        apply ctrl_eliminate hd (((hx j hj').sub (hx i h₀)).trans_tendsto hd.1)
          (ha j hj' i h₀ hn) ht hne (hc _ hj')
        intro D
        have hd' := commutator_drop E hne hr D
        rw [hE] at hd'
        exact step _ hd' _ (revise_bounded hd r X Y D hx hc h₀)
          (hz.revise_at hd r D hx hc h₀) _ rfl
          (fun n => ⟨⟨C i n,hC n⟩,(revise_at_self _ _ _ _ _ _ _ _).symm⟩) j hj'
    obtain ⟨E,hE,hv⟩ := (hc _ h₀).range
    exact hh _ C hc hz E rfl hv

end PlanarTiling.Flat
