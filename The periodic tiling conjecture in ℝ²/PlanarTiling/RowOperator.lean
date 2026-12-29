import PlanarTiling.Radical
import PlanarTiling.Directional

/-! Integer row operators graded by a transverse coordinate. A mask
in row t looks only at the level h x - t when evaluated at x. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function

def Row (h : Plane →+ ℝ) (t : ℝ) (p : Pol) : Prop :=
  ∀ a ∈ p.support, h a = -t

def CrossBound (h : Plane →+ ℝ) (A : ℝ) (f : Config) : Prop :=
  ∀ x, f x ≠ 0 → |h x| ≤ A

variable {h : Plane →+ ℝ} {A t s : ℝ} {p q : Pol} {f g : Config} {x : Plane}

theorem Row.query (hp : Row h t p) (he : act p f x ≠ 0) :
    ∃ y, f y ≠ 0 ∧ h y = h x - t := by
  rw [as_sum] at he
  obtain ⟨a,ha,hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨x+a,right_ne_zero_of_mul hf,by rw [map_add,hp a ha,sub_eq_add_neg]⟩

theorem Row.congr (hp : Row h t p) (he : ∀ y, h y = h x - t → f y = g y) :
    act p f x = act p g x := by
  rw [as_sum,as_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [he _ (show h (x+a) = h x-t by rw [map_add,hp a ha,sub_eq_add_neg])]

theorem Row.band (hp : Row h t p) (hf : CrossBound h A f) (he : act p f x ≠ 0) :
    |h x - t| ≤ A := by
  obtain ⟨y,hy,h1⟩ := hp.query he
  rw [← h1]
  exact hf _ hy

theorem Row.zero_below (hp : Row h t p) {c : ℝ}
    (hf : ∀ y, h y < c → f y = 0) (hx : h x < c+t) : act p f x = 0 := by
  by_contra hn
  obtain ⟨y,hy,e⟩ := hp.query hn
  exact hy (hf _ (by linarith))

theorem act_swap (p q : Pol) (f : Config) :
    act p (act q f) = act q (act p f) := by
  rw [act_product,mul_comm,act_product]

theorem Row.radical_below (hp : Row h t p) (hf : Limited f) (c : ℝ)
    (hz : ∀ x, h x < c + t → act p (act p f) x = 0) :
    ∀ y, h y < c → act p f y = 0 := by
  let g : Config := fun x => if h x < c-t then f x else 0
  have low (x : Plane) (hx : h x < c) : act p g x = act p f x := by
    refine hp.congr (fun y he => ?_)
    exact if_pos (by linarith)
  have high (x : Plane) (hx : c ≤ h x) : act p g x = 0 := by
    by_contra hn
    obtain ⟨y,hy,e⟩ := hp.query hn
    exact hy (if_neg (by linarith))
  have he : act p (act p g) = 0 := by
    funext x
    by_cases hx : h x < c+t
    · exact (hp.congr fun y e => low y (by linarith)).trans (hz x hx)
    by_contra hn
    obtain ⟨y,hy,e⟩ := hp.query hn
    exact hy (high y (by linarith))
  obtain ⟨B,hB⟩ := hf
  have hb (x : Plane) : (g x).natAbs ≤ B := by
    unfold g
    split
    · exact hB x
    · simp
  intro y hy
  rw [← low _ hy,act_radical hb he,Pi.zero_apply]

end PlanarTiling.Shift
