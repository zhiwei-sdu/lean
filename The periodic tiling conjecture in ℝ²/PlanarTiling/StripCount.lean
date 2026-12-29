import PlanarTiling.VerticalStrips

/-! Count multiplicities with labels. A bounded displacement cannot inject
a larger number of copies of the integer line into a smaller one. -/
noncomputable section
namespace PlanarTiling

theorem line_capacity {A B : Type*} [Fintype A] [Fintype B]
    (f : A × ℤ → B × ℤ) (h : Function.Injective f)
    (r : ℕ) (hr : ∀ q, -(r:ℤ) ≤ (f q).2 - q.2 ∧ (f q).2 - q.2 ≤ r) :
    Fintype.card A ≤ Fintype.card B := by
  classical
  let n := Fintype.card B * (2*r) + 1
  let s := (Finset.univ : Finset A) ×ˢ Finset.Ico (0:ℤ) (n:ℤ)
  let t := (Finset.univ : Finset B) ×ˢ Finset.Ico (-(r:ℤ)) ((n:ℤ)+r)
  have hm : Set.MapsTo f (s : Set (A × ℤ)) (t : Set (B × ℤ)) := by
    intro q hq
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp hq).2
    have := hr q
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Ico.mpr (by omega)⟩
  have hc := Finset.card_le_card_of_injOn f hm h.injOn
  simp only [s,t,Finset.card_product,Finset.card_univ,Int.card_Ico,sub_zero,Int.toNat_natCast,
    show ((n:ℤ)+r- -r).toNat = n+2*r by omega] at hc
  by_contra! hn
  have ht := (Nat.mul_le_mul_right n (show Fintype.card B + 1 ≤ Fintype.card A from hn)).trans hc
  rw [add_mul,one_mul,mul_add (Fintype.card B) n (2*r)] at ht
  unfold n at ht
  omega

namespace Rates
open Set MeasureTheory Dilate

open Classical in
def bit (S : Region) (x : Plane) : ℕ := if x ∈ S then 1 else 0

theorem bit_le (S : Region) (x : Plane) : bit S x ≤ 1 := by
  unfold bit
  split <;> decide

theorem bit_unique {J : Type} [Fintype J] (S : J → Region) (x : J → Plane) :
    (∑ i, bit (S i) (x i)) = 1 ↔ ∃! i, x i ∈ S i := by
  classical
  simp only [bit,Finset.sum_boole,Nat.cast_id,Finset.card_eq_one]
  constructor
  · rintro ⟨i,hi⟩
    have e (j : J) : x j ∈ S j ↔ j = i := by
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using
        (show j ∈ Finset.univ.filter (fun j => x j ∈ S j) ↔ j ∈ ({i}:Finset J) by rw [hi])
    exact ⟨i,(e i).mpr rfl,fun j => (e j).mp⟩
  · rintro ⟨i,hi,hu⟩
    refine ⟨i,?_⟩
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hu j,by rintro rfl; exact hi⟩

variable {I : Type} [Fintype I] {B : Rates I} {D : I → Type} [∀ i, Fintype (D i)]
    {d : ∀ i, D i → Plane} {Ω : Region}

theorem select_count (B : Rates I) (d : ∀ i, D i → Plane) (Ω : Region) :
    B.Select d Ω ↔ ∀ᵐ x ∂volume, ∑ i, count (d i) (bit (B.layer Ω i)) x = 1 := by
  have he (x : Plane) :
      (∑ i, count (d i) (bit (B.layer Ω i)) x) = 1 ↔
      ∃! q : Label D, x-d q.1 q.2 ∈ B.layer Ω q.1 := by
    rw [← bit_unique (J := Label D) (fun i => B.layer Ω i.1) (fun i => x - d i.1 i.2)]
    rw [Fintype.sum_sigma]
    rfl
  simp only [Select,he]

omit [Fintype I] in
theorem strip_count (h : B.Select d Ω) (i : I) :
    ∀ᵐ x ∂volume, count (d i) (bit (B.layer Ω i)) x = bit (B.strip d Ω i) x := by
  classical
  filter_upwards [h] with x hx
  by_cases hi : x ∈ B.strip d Ω i
  · rw [show bit (B.strip d Ω i) x = 1 from if_pos hi]
    obtain ⟨j,hj⟩ := hi
    refine (bit_unique (fun _ : D i => B.layer Ω i) (fun k => x-d i k)).mpr ⟨j,hj,?_⟩
    intro k hk
    exact Sigma.mk.inj_iff.mp (hx.unique (y₁ := ⟨i,k⟩) (y₂ := ⟨i,j⟩) hk hj)
      |>.2 |> eq_of_heq
  · rw [show bit (B.strip d Ω i) x = 0 from if_neg hi]
    exact Finset.sum_eq_zero fun j _ => if_neg fun hj => hi ⟨j,hj⟩

omit [Fintype I] in
theorem count_card (i j : I) (x : Plane) [Fintype {a : D i // x-d i a ∈ B.strip d Ω j}] :
    count (d i) (bit (B.strip d Ω j)) x =
    Fintype.card {a : D i // x-d i a ∈ B.strip d Ω j} := by
  classical
  rw [Fintype.card_subtype]
  simp only [count,bit,Finset.sum_boole,Nat.cast_id]

end Rates
end PlanarTiling
