import PlanarTiling.CornerAlgebra

/-! Finite translation operators on arbitrary (possibly infinite) configurations.
Offsets act by addition. No summability assumptions on the configuration. -/
noncomputable section
namespace PlanarTiling.Shift
open AddMonoidAlgebra

variable {G R : Type*} [AddCommGroup G] [CommRing R]

abbrev RingOf (R G : Type*) [CommRing R] [AddCommGroup G] := AddMonoidAlgebra R G

def atPoint (f : G → R) (x : G) : RingOf R G →+ R :=
  Finsupp.liftAddHom (fun g => AddMonoidHom.mulRight (f (x+g)))

def act (a : RingOf R G) (f : G → R) (x : G) : R := atPoint f x a

@[simp] theorem act_single (f : G → R) (x g : G) (r : R) :
    act (single g r) f x = r * f (x+g) := by
  change (Finsupp.liftAddHom (fun g => AddMonoidHom.mulRight (f (x+g))))
    (Finsupp.single g r) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_single_index]
  · rfl
  · exact map_zero _

@[simp] theorem act_zero (f : G → R) (x : G) :
    act 0 f x = 0 := map_zero (atPoint f x)

@[simp] theorem act_one (f : G → R) (x : G) : act 1 f x = f x := by
  change act (single 0 1) f x = _
  rw [act_single, one_mul, add_zero]

theorem act_add (a b : RingOf R G) (f : G → R) (x : G) :
    act (a+b) f x = act a f x + act b f x := map_add (atPoint f x) a b

theorem act_sub (a b : RingOf R G) (f : G → R) (x : G) :
    act (a-b) f x = act a f x - act b f x := map_sub (atPoint f x) a b

theorem act_sum {ι : Type*} (s : Finset ι) (a : ι → RingOf R G) (f : G → R) (x : G) :
    act (∑ i ∈ s, a i) f x = ∑ i ∈ s, act (a i) f x := map_sum (atPoint f x) a s

theorem act_mul_single (g : G) (r : R) (b : RingOf R G) (f : G → R) (x : G) :
    act (single g r * b) f x = r * act b f (x+g) := by
  induction b using Finsupp.induction₂ with
  | zero => rw [mul_zero,act_zero,act_zero,mul_zero]
  | add_single h t b _ _ ih =>
    let b' : RingOf R G := b
    change act (single g r * b') f x = r * act b' f (x+g) at ih
    change act (single g r * (b' + single h t)) f x = r * act (b' + single h t) f (x+g)
    rw [mul_add,act_add,act_add,ih,mul_add,single_mul_single,act_single,act_single,
      add_assoc,mul_assoc]

theorem act_mul (a b : RingOf R G) (f : G → R) (x : G) :
    act (a*b) f x = act a (act b f) x := by
  induction a using Finsupp.induction₂ with
  | zero => rw [zero_mul,act_zero,act_zero]
  | add_single g r a _ _ ih =>
    let a' : RingOf R G := a
    change act (a' * b) f x = act a' (act b f) x at ih
    change act ((a' + single g r) * b) f x = act (a' + single g r) (act b f) x
    rw [add_mul,act_add,act_add,ih,act_mul_single,act_single]

@[simp] theorem act_zero_function (a : RingOf R G) (x : G) : act a 0 x = 0 := by
  induction a using Finsupp.induction₂ with
  | zero => rw [act_zero]
  | add_single g r a _ _ ih =>
    let a' : RingOf R G := a
    change act a' 0 x = 0 at ih
    change act (a' + single g r) 0 x = _
    rw [act_add,ih,act_single,Pi.zero_apply,mul_zero,add_zero]

theorem annihilator (a : RingOf R G) {b : RingOf R G} {f : G → R}
    (h : act b f = 0) : act (a*b) f = 0 := by
  funext x
  rw [act_mul,h,act_zero_function,Pi.zero_apply]

theorem char_ring (p : ℕ) : CharP (RingOf (ZMod p) G) p := by
  classical
  constructor
  intro n
  let ι : ZMod p →+* RingOf (ZMod p) G := singleZeroRingHom
  rw [← map_natCast ι, ← CharP.cast_eq_zero_iff (ZMod p) p n]
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  have e := congrArg (fun a : RingOf (ZMod p) G => a 0) h
  change (single (0:G) (n:ZMod p)) 0 = 0 at e
  simpa only [single_apply,if_true] using e

end PlanarTiling.Shift
