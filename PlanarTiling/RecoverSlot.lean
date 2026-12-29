import PlanarTiling.CancelJet

/-! Recover the final slot one order at a time. The derivative step
strictly decreases its coefficient dimension. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y r : A} {D : Derivation ℂ A A}
    {s : ℕ → Plane} {E : Submodule ℂ A} {u : ℕ → E}
variable {θ : SeqR} {c₀ : ℕ → A}
variable {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → A}
variable [DecidableEq I] {i : I}

theorem Cancels.recover (hz : Cancels θ X Y (insert i S) x C) (hd : Scale θ)
    (hi : i ∉ S) (hx : ∀ j ∈ insert i S, x j =O[L] θ)
    (hc : Ctrl 1 (C i)) (ho : ∀ j ∈ S, FlatAt θ (C j)) : FlatAt θ (C i) := by
  intro k
  induction k with
  | zero => rwa [pow_zero]
  | succ k ih =>
    have ha := hz k
    simp only [Finset.sum_insert hi] at ha
    have hb := sumCtrl (p := θ^(k+1)) (u := fun j n =>
      C j n * part k (Form X Y (x j n))) S (fun j hj =>
        (ho j hj _).mulBound ((ctrl_form (hx j (Finset.mem_insert_of_mem hj)) X Y).part_bound hd k))
    have he := ha.sub hb
    simp only [add_sub_cancel_right] at he
    have ht := ih.mul ((ctrl_form (hx i (Finset.mem_insert_self _ _)) X Y).part_small hd k)
    rw [pow_succ] at he ⊢
    simpa only [mul_sub,mul_one,sub_sub_cancel] using he.sub ht

omit [DecidableEq I] in
theorem revise_at_self (r X Y : A) (D : Derivation ℂ A A) (x : I → ℕ → Plane)
    (C : I → ℕ → A) (i : I) (n : ℕ) :
    revise r X Y D x C i i n = commutator r D (C i n) := by
  simp [revise,shifted,Form]

theorem commutator_drop (E : Submodule ℂ A) [FiniteDimensional ℂ E]
    (hr : r ≠ 0) (he : r ∈ E) (D : Derivation ℂ A A) :
    finrank ℂ (LinearMap.range ((commutator r D).comp E.subtype)) < finrank ℂ E := by
  let f := (commutator r D).comp E.subtype
  have hh : (⟨r,he⟩ : E) ∈ LinearMap.ker f := by
    change r * D r - D r * r = 0
    rw [mul_comm,sub_self]
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h] at hh
    have hz : (⟨r,he⟩ : E) = 0 := hh
    exact hr (congrArg Subtype.val hz)
  haveI : Nontrivial (LinearMap.ker f) := Submodule.nontrivial_iff_ne_bot.mpr hk
  have hp : 0 < finrank ℂ (LinearMap.ker f) := Module.finrank_pos (R := ℂ) (M := LinearMap.ker f)
  have ht := f.finrank_range_add_finrank_ker
  change finrank ℂ (LinearMap.range f) < finrank ℂ E
  omega

end PlanarTiling.Flat
