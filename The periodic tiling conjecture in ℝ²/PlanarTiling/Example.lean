import PlanarTiling.Matched
import PlanarTiling.Partial

/-! A rank-one complement for the actual tile. We only study the set of
centers in (6.1) here. Other complements are outside this argument. -/

noncomputable section
namespace PlanarTiling.Construction
open Reading Masks

private theorem descent (n : ℕ) :
    ∀ a b : ℤ, a*a = 2*(b*b) → (a*a).toNat = n → b ≠ 0 → False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b e en hb
    have hp : 0 < b*b := mul_self_pos.mpr hb
    have hd : 2 ∣ a := by
      have hm : (a*a)%2 = 0 := by rw [e]; omega
      rw [Int.mul_emod] at hm
      by_contra hn
      have h1 : a%2 = 1 := by omega
      rw [h1] at hm
      contradiction
    obtain ⟨u,rfl⟩ := hd
    have hu : u ≠ 0 := by intro h; rw [h] at e; simp at e; omega
    exact ih (b*b).toNat (by omega) b u (by linarith only [e]) rfl hu

theorem sqrt_two_times_int {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    Real.sqrt 2 * (m:ℝ) ≠ (n:ℝ) := by
  intro h
  have eq : (n:ℝ)*n = 2*((m:ℝ)*m) := by
    rw [← h,mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact descent _ n m (by exact_mod_cast eq) rfl hm

theorem beta_times_int {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    beta * (m:ℝ) * D ≠ (n:ℝ) := by
  intro h
  apply sqrt_two_times_int hm (2*(N:ℤ)*n)
  rw [beta,alpha,parameters.2.2.1,parameters.2.2.2] at h
  rw [parameters.2.2.1]
  push_cast
  norm_num at h ⊢
  linarith only [h]

variable {a : Matching}

theorem first_active : Active a false 0 0 := by
  change (0:ℤ)%K=0 ∧ (0:ℤ)%2=0
  decide

theorem mark {b : Bool} {h q : ℤ} (he : ExcludesZero a) (ha : Active a b h q) :
    h%J = 0 ↔ b = false := by
  cases b
  · exact iff_of_true (by
      rw [← Int.emod_emod_of_dvd h (show J ∣ K by decide), ha.1, Int.zero_emod]) rfl
  · refine ⟨fun e => ?_,by simp⟩
    simp only [Active,if_true,e] at ha
    exact (he _ _ _ ha).elim

theorem vertical_shift {v : Plane} {k : ℤ} (he : ExcludesZero a)
    (hv : Period (centers a) v) (hx : v.1 = (k:ℝ)) (hk : k%J = 0)
    {b : Bool} {h q : ℤ} (ha : Active a b h q) :
    ∃ r : ℤ, v.2 = Slope b * v.1 + (r:ℝ) / D := by
  have hc : center b h q ∈ centers a := ⟨b,h,q,ha,rfl⟩
  obtain ⟨c,g,r,hc',hg⟩ := (hv _).mp hc
  have ex : (g:ℝ) = (h:ℝ) + v.1 := congrArg Prod.fst hg
  rw [hx] at ex
  have eg : g = h + k := by exact_mod_cast ex
  have em : g%J = h%J := by
    rw [eg,Int.add_emod,hk,add_zero,Int.emod_emod]
  have ec : c = false ↔ b = false := by rw [← mark he hc',← mark he ha,em]
  have eb : c = b := by cases c <;> cases b <;> simp at ec ⊢
  subst c
  have ey : Slope b * (g:ℝ) + (r:ℝ)/D =
      Slope b * h + (q:ℝ)/D + v.2 := congrArg Prod.snd hg
  refine ⟨r-q,?_⟩
  rw [ex,← hx,mul_add] at ey
  rw [Int.cast_sub, sub_div]
  linarith only [ey]

theorem all_vertical {h q : ℤ} (he : ExcludesZero a) (hs : Active a true h q)
    {v : Plane} (hv : Period (centers a) v) : v.1 = 0 := by
  have ho : (0:Plane) ∈ centers a :=
    ⟨false,0,0,first_active,by simp [center]⟩
  obtain ⟨b,g,r,_,hg⟩ := (hv 0).mp ho
  rw [zero_add] at hg
  have ex : v.1 = (g:ℝ) := congrArg Prod.fst hg.symm
  have ew : (J • v).1 = ((J*g:ℤ):ℝ) := by
    rw [Prod.smul_fst,zsmul_eq_mul,ex,Int.cast_mul]
  have hk : (J*g)%J = 0 := by simp
  obtain ⟨i,hi⟩ := vertical_shift he (hv.int_mul J) ew hk first_active
  obtain ⟨j,hj⟩ := vertical_shift he (hv.int_mul J) ew hk hs
  simp only [Slope,Bool.false_eq_true,if_false,zero_mul,zero_add] at hi
  simp only [Slope,if_true,ew] at hj
  by_contra hn
  have hg0 : g ≠ 0 := by intro f; simp [ex,f] at hn
  apply beta_times_int (mul_ne_zero (show J ≠ 0 by decide) hg0) (i-j)
  rw [Int.cast_sub, show beta * (↑(J*g):ℝ) = (i:ℝ)/D - (j:ℝ)/D by linarith only [hi,hj],
    ← sub_div, div_mul_cancel₀ _ (by rw [parameters.2.2.2]; norm_num)]

theorem matched_not_full {B : Family} (hb : PartialTilings B) (pa : Paired B a)
    (he : ExcludesZero a) : ¬ Full (centers a) := by
  obtain ⟨n,hn,_⟩ := second_exists hb pa false 1 0 0 (by unfold F; decide)
  have hs : Active a true (1-(n:ℤ)) 0 := by
    simpa [Active,optionOK,smallDigit] using hn.2
  rintro ⟨v,w,hd,hv,hw⟩
  exact hd (by simp [det,all_vertical he hs hv,all_vertical he hs hw])

theorem rank_one_example :
    ∃ Λ, Covers starTile Λ ∧ (∃ P : Presentation, P.Realizes Λ ∧ P.Two) ∧
      ¬ Full Λ ∧ periodRank Λ = 1 := by
  obtain ⟨a,he,pa⟩ := make_pairs partial_family
  have hf := matched_not_full partial_family pa he
  obtain ⟨P,hp,ht⟩ := present_centers he hf
  exact ⟨centers a,covers_of_horizontal (horizontal_of_pairs partial_family pa),
    ⟨P,hp,ht⟩,hf,by simp [periodRank,hf,hp.hasPeriod]⟩

end PlanarTiling.Construction
