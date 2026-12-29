import PlanarTiling.AnchorClasses

/-! Periodic targets, including the level-one tiling equation.
On bounded windows the convolution only tests a bounded patch. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter MeasureTheory Metric
open scoped Pointwise

def Solves (Ω : Region) (f G : Config) : Prop :=
  ∀ᵐ x ∂volume, conv (lamp Ω) f x = G x

def TargetPeriods (L : AddSubgroup Plane) (G : Config) : Prop := ∀ a ∈ L, Invariant G a

def Binary (f : Config) : Prop := ∀ x, f x = 0 ∨ f x = 1

variable {Ω Λ : Region} {L : AddSubgroup Plane} {f g G : Config}

theorem lamp_binary (S : Region) : Binary (lamp S) := by
  intro x
  unfold lamp
  split <;> simp

theorem Binary.lamp_eq (h : Binary f) : lamp (support f) = f := by
  funext x
  rcases h x with he|he
  · exact (lamp_off (notMem_support.mpr he)).trans he.symm
  · exact (lamp_on (show x ∈ support f by rw [mem_support,he]; decide)).trans he.symm

theorem Binary.limited (h : Binary f) : Limited f := by
  rw [← h.lamp_eq]
  exact ⟨1,lamp_bound _⟩

theorem LocalCopy.binary (h : LocalCopy g f) (hb : Binary f) : Binary g := by
  intro x
  obtain ⟨a,ha⟩ := h _ (finite_singleton x).isBounded
  rw [ha _ rfl]
  exact hb _

theorem conv_unique {x : Plane} (he : conv (lamp Ω) (lamp Λ) x = 1) :
    ∃! a : Plane, a ∈ Λ ∧ x-a ∈ Ω := by
  classical
  let b := fun a => lamp Λ a * lamp Ω (x-a)
  change ∑ᶠ a, b a = 1 at he
  have ha : (support b).Finite := by
    by_contra hn
    exact zero_ne_one ((finsum_of_infinite_support hn).symm.trans he)
  have hs (a : Plane) : a ∈ ha.toFinset ↔ a ∈ Λ ∧ x-a ∈ Ω := by
    rw [ha.mem_toFinset,mem_support,show b a = lamp Λ a * lamp Ω (x-a) from rfl,mul_ne_zero_iff]
    change (a ∈ support (lamp Λ) ∧ x-a ∈ support (lamp Ω)) ↔ _
    rw [lamp_support,lamp_support]
  have hk : ha.toFinset.card = 1 := by
    have hb : ∑ᶠ a, b a = (ha.toFinset.card : ℤ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := ha.toFinset)
        (fun _ hx => ha.mem_toFinset.mpr hx)]
      calc
        _ = ∑ _a ∈ ha.toFinset, (1:ℤ) := by
          apply Finset.sum_congr rfl
          intro a h
          obtain ⟨h1,h2⟩ := (hs a).mp h
          rw [show b a = lamp Λ a * lamp Ω (x-a) from rfl,lamp_on h1,lamp_on h2,one_mul]
        _ = _ := by simp
    rw [hb] at he
    exact_mod_cast he
  obtain ⟨a,ha'⟩ := Finset.card_eq_one.mp hk
  simp only [← hs,ha',Finset.mem_singleton]
  exact ⟨a,rfl,fun _ h => h⟩

theorem Solves.covers (h : Solves Ω f 1) (hb : Binary f)
    (hc : (support f).Countable) : Covers Ω (support f) := by
  refine ⟨hc,?_⟩
  filter_upwards [h] with x hx
  exact conv_unique (by rwa [hb.lamp_eq])

theorem conv_local (x : Plane) (h : ∀ y, x-y ∈ Ω → g y = f y) :
    conv (lamp Ω) g x = conv (lamp Ω) f x := by
  apply finsum_congr
  intro y
  by_cases he : x-y ∈ Ω
  · rw [h _ he]
  · rw [lamp_off he,mul_zero,mul_zero]

theorem Solves.moved (h : Solves Ω f G) (hp : TargetPeriods L G) {a : Plane}
    (ha : a ∈ L) : Solves Ω (move f a) G := by
  filter_upwards [(plane_translate (-a)).quasiMeasurePreserving.ae h] with x hx
  rw [sub_neg_eq_add,hp a ha x] at hx
  exact (conv_shift _ _ a x).trans hx

theorem Along.solves (h : Along L g f) (ha : Bornology.IsBounded Ω)
    (hp : TargetPeriods L G) (hs : Solves Ω f G) : Solves Ω g G := by
  have hw (n : ℕ) : ∀ᵐ x ∂volume, x ∈ ball (0:Plane) n → conv (lamp Ω) g x = G x := by
    obtain ⟨a,h1,h2⟩ := h _ ((isBounded_ball (x := (0:Plane)) (r := (n:ℝ))).sub ha)
    filter_upwards [hs.moved hp h1] with x hx he
    exact (conv_local (f := move f a) x (fun y hy =>
      h2 y ⟨x,he,x-y,hy,sub_sub_cancel x y⟩)).trans hx
  filter_upwards [ae_all_iff.mpr hw] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
  exact hx n hn

end PlanarTiling.Shift
