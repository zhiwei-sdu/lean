import PlanarTiling.LocalDirection

/-! With at most two colours left, compare a shifted covering with
the original one after subtracting the displacement of one colour. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Function Filter MeasureTheory Topology Metric Shift
variable {K X : Type*} {i j : K}

def PairColor (i j : K) (a : K → ℤ) := ColorAt a i ∨ ColorAt a j

theorem PairColor.off {a : K → ℤ} (h : PairColor i j a) {k : K} (hi : k ≠ i) (hj : k ≠ j) :
    a k = 0 := h.elim (fun h => h.2 k hi) (fun h => h.2 k hj)

theorem PairColor.total {a : K → ℤ} (h : PairColor i j a) (hne : i ≠ j) :
    a i + a j = 1 := by
  rcases h with hi|hj
  · rw [hi.1,hi.2 j (Ne.symm hne),add_zero]
  · rw [hj.2 i hne,hj.1,zero_add]

theorem pair_shift [Fintype K] (hne : i ≠ j) {a b v : K → ℤ}
    (ha : PairColor i j a) (hb : PairColor i j b)
    (hi : v i = b i) (hj : v j = a j)
    (hv : ∀ k, k ≠ i → k ≠ j → v k = 0) (hs : ∑ k, v k = 1) : a = b := by
  classical
  have he : b i + a j = 1 := by
    rw [← hi,← hj,← hs,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    symm
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ _⟩)]
    exact fun k hk h => hv k (Finset.mem_erase.mp hk).1 h
  have h1 := ha.total hne
  have h2 := hb.total hne
  funext k
  by_cases hk : k = i
  · subst k
    omega
  by_cases hk' : k = j
  · subst k
    omega
  rw [ha.off hk hk',hb.off hk hk']

variable [Fintype K] {l : Filter X} [l.NeBot] {p : Plane} {R : ℝ} {F : K → Config}
    {h : X → K → Plane}

theorem TwoColors.direction (ht : TwoColors p F) (hR : 0 < R)
    (hm : ∀ k, Measurable (F k))
    (hl : ∀ k, Tendsto (fun n => h n k) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n))
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball p R → ∑ k, F k (x+h n k) = 1) :
    ∃ d : Plane, d ≠ 0 ∧ Straight p d F := by
  classical
  obtain ⟨i,j,r,hr,he⟩ := ht
  let V := fun x k => F k x
  change ∀ᵐ x ∂volume, x ∈ ball p r → PairColor i j (V x) at he
  by_cases hne : i = j
  · subst j
    let d : Plane := (0,1)
    let A := fun k (_ : ℝ) => if k = i then (1:ℤ) else 0
    refine ⟨d,by simp [d],AlongRay.straight ⟨A,r,hr,?_⟩⟩
    filter_upwards [he] with x hx hx' k
    have hi' : ColorAt (V x) i := (hx hx').elim id id
    by_cases hk : k = i
    · subst k
      exact hi'.1.trans (if_pos rfl).symm
    · exact (hi'.2 k hk).trans (if_neg hk).symm
  let a := min R r / 2
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a < R := by unfold a; linarith [min_le_left R r]
  have h₂ : a < r := by unfold a; linarith [min_le_right R r]
  let z := fun n k => h n k - h n j
  have hz (k) : Tendsto (fun n => z n k) l (𝓝 0) := by
    simpa only [z,sub_zero] using (hl k).sub (hl j)
  have hw : ∀ᶠ n in l, ∀ k, ∀ᵐ x ∂volume, x ∈ ball p a → PairColor i j (V (x+z n k)) :=
    eventually_all.mpr fun k => small_local plane_translate h₂
      (P := fun _ x => PairColor i j (V x)) (Eventually.of_forall fun _ => he) (hz k)
  have ht' := small_local plane_translate h₁ hs (u := fun n => -h n j)
    (by simpa only [neg_zero] using (hl j).neg)
  let v := fun n => if h n i = h n j then ((0,1) : Plane) else z n i
  have hv (n) : v n ≠ 0 := by
    unfold v
    split
    · simp
    · rename_i hn
      exact sub_ne_zero.mpr hn
  have heq : v =ᶠ[l] fun n => z n i :=
    hi.mono fun _ h' => if_neg (fun hh => hne (h' hh))
  apply local_periods ha hm hv ((hz i).congr' heq.symm)
  filter_upwards [hw,ht',heq] with n hn hn' he'
  filter_upwards [ae_all_iff.mpr hn,hn',he] with x hx hx' hx'' hxa k
  have huv (j) := hx j hxa
  let g := fun k => F k (x+z n k)
  have hg : ∑ k, g k = 1 := by
    rw [← hx' hxa]
    apply Finset.sum_congr rfl
    intro k _
    unfold g z
    congr 1
    abel
  have eq := pair_shift hne (hx'' (ball_subset_ball h₂.le hxa)) (huv i)
    (v := g) rfl (by simp [V,g,z]) (fun t ht₁ ht₂ => (huv t).off ht₁ ht₂) hg
  rw [he']
  exact congrFun eq k

end PlanarTiling.Ray
