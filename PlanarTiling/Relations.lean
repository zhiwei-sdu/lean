import PlanarTiling.Extreme

/-! Fraction-free elimination. A finite family of compact pieces can be
replaced by integer masks preserving every linear translation identity.
The distinguished nonzero function must stay nonzero. -/
noncomputable section
namespace PlanarTiling.Shift
open AddMonoidAlgebra
variable {I G : Type*} [AddCommGroup G]

theorem distribute (a : RingOf ℤ G) (f g : G → ℤ) :
    act a (f+g) = act a f + act a g := by
  funext x
  simp only [as_sum,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem act_finite_sum (p : RingOf ℤ G) (s : Finset I) (F : I → G → ℤ) :
    act p (∑ i ∈ s, F i) = ∑ i ∈ s, act p (F i) := by
  funext x
  simp only [as_sum,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem act_product (p q : RingOf ℤ G) (F : G → ℤ) :
    act p (act q F) = act (p*q) F := (funext (act_mul _ _ _)).symm

theorem act_minus (p q : RingOf ℤ G) (F : G → ℤ) :
    act (p-q) F = act p F - act q F := funext (act_sub p q F)

theorem act_vanish (p : RingOf ℤ G) : act p 0 = 0 := funext (act_zero_function _)

theorem act_null (f : G → ℤ) : act 0 f = 0 := funext (act_zero f)

abbrev Pol := RingOf ℤ Plane
abbrev Config := Plane → ℤ

def Preserves (F : Config) (U : I → Config) (s : Finset I) (H : Pol) (V : I → Pol) : Prop :=
  ∀ (a : Pol) (w : I → Pol), act a F + ∑ i ∈ s, act (w i) (U i) = 0 →
    a * H + ∑ i ∈ s, w i * V i = 0

variable {F : Config} {U : I → Config} {H : Pol} {V : I → Pol}

theorem drop_column [DecidableEq I] {s : Finset I} {j : I} (hj : j ∉ s)
    {a b : Pol} {u v : I → Pol}
    (ha : act a F + ∑ i ∈ insert j s, act (u i) (U i) = 0)
    (hb : act b F + ∑ i ∈ insert j s, act (v i) (U i) = 0) :
    act (v j*a-u j*b) F + ∑ i ∈ s, act (v j*u i-u j*v i) (U i) = 0 := by
  have h1 := congrArg (act (v j)) ha
  have h2 := congrArg (act (u j)) hb
  simp only [Finset.sum_insert hj,distribute,act_product,act_finite_sum,act_vanish] at h1 h2
  rw [mul_comm (v j) (u j)] at h1
  simp only [act_minus,Finset.sum_sub_distrib]
  have e := congrArg₂ (fun x y : Config => x-y) h1 h2
  dsimp only at e
  rw [sub_self] at e
  rw [← e]
  abel

theorem extend [DecidableEq I] {s : Finset I} {j : I} (hj : j ∉ s)
    (hn : H ≠ 0) (hp : Preserves F U s H V) :
    ∃ (H' : Pol) (V' : I → Pol), H' ≠ 0 ∧ Preserves F U (insert j s) H' V' := by
  classical
  by_cases he : ∃ (b : Pol) (v : I → Pol), v j ≠ 0 ∧
      act b F + ∑ i ∈ insert j s, act (v i) (U i) = 0
  · obtain ⟨b,v,hv,hb⟩ := he
    let W : I → Pol := fun i => if i = j then -(b*H + ∑ k ∈ s, v k*V k) else v j*V i
    refine ⟨v j * H,W,mul_ne_zero hv hn,?_⟩
    intro a u ha
    have h := hp _ _ (drop_column hj ha hb)
    have es : (∑ i ∈ s, u i * W i) = v j * ∑ i ∈ s, u i * V i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        rw [show W i = v j * V i from if_neg (show i ≠ j from fun e => hj (e ▸ hi)),mul_left_comm]
    rw [Finset.sum_insert hj,es,show W j = _ from if_pos (rfl : j=j)]
    simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at h
    linear_combination h
  · refine ⟨H,V,hn,?_⟩
    intro a w ha
    have hw : w j = 0 := Classical.byContradiction fun hn' => he ⟨a,w,hn',ha⟩
    rw [Finset.sum_insert hj,hw,act_null,zero_add] at ha
    rw [Finset.sum_insert hj,hw,zero_mul,zero_add]
    exact hp _ _ ha

theorem replacement (hb : Bornology.IsBounded (Function.support F)) (hf : F ≠ 0)
    (U : I → Config) (s : Finset I) :
    ∃ (H : Pol) (V : I → Pol), H ≠ 0 ∧ Preserves F U s H V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,0,one_ne_zero,?_⟩
    intro a w h
    rw [Finset.sum_empty,add_zero] at h
    rw [free_translate hb hf h,zero_mul,Finset.sum_empty,add_zero]
  | @insert j s hj ih =>
    obtain ⟨H,V,hn,hp⟩ := ih
    exact extend hj hn hp

end PlanarTiling.Shift
