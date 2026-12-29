import PlanarTiling.Products
import PlanarTiling.Rank
import PlanarTiling.VerticalStrips

/-! Configurations invariant under a translation. A bounded sequence
with zero second difference on a line is constant on that line. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function
open scoped Pointwise

def Invariant (f : Config) (u : Plane) : Prop := ∀ x, f (x+u) = f x

def Limited (f : Config) : Prop := ∃ B : ℕ, ∀ x, (f x).natAbs ≤ B

def line (x u : Plane) : Region := {y | ∃ k : ℤ, y = x+k • u}

variable {f : Config} {u v : Plane}

theorem invariant_iff : Invariant f u ↔ act (delta u) f = 0 := by
  constructor
  · intro h
    funext x
    rw [delta_apply,h x,sub_self,Pi.zero_apply]
  · intro h x
    have he := congrFun h x
    rw [delta_apply,Pi.zero_apply,sub_eq_zero] at he
    exact he.symm

theorem Invariant.add (hu : Invariant f u) (hv : Invariant f v) : Invariant f (u+v) := by
  intro x
  rw [← add_assoc,hv _,hu _]

theorem Invariant.neg (hu : Invariant f u) : Invariant f (-u) := by
  intro x
  simpa only [neg_add_cancel_right] using (hu (x+ -u)).symm

theorem Invariant.zsmul (hu : Invariant f u) (n : ℤ) : Invariant f (n • u) := by
  induction n using Int.induction_on with
  | zero => simp [Invariant]
  | succ n ih => simpa only [add_zsmul,one_zsmul] using ih.add hu
  | pred n ih => simpa only [sub_eq_add_neg,add_zsmul,neg_zsmul,one_zsmul] using ih.add hu.neg

theorem Invariant.period (hu : Invariant f u) : Period (support f) u :=
  fun x => by simp only [mem_support,hu x]

theorem Invariant.progression (hu : Invariant f u) {x : Plane} (hx : x ∈ support f) :
    line x u ⊆ support f := by
  rintro _ ⟨k,rfl⟩
  exact ((hu.zsmul k).period x).mp hx

theorem Limited.act (h : Limited f) (p : Pol) : Limited (Shift.act p f) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨mass p.support (fun i => p i)*B,fun x => ?_⟩
  have he := mask_bound p.support (fun i => p i) id hB x
  rwa [as_mask] at he

theorem square_period (hb : Limited f) (hu : Invariant (act (delta u) f) u) :
    Invariant f u := by
  obtain ⟨B,hB⟩ := hb
  intro x
  let a := act (delta u) f x
  have h (n : ℕ) : f (x+(n:ℤ) • u) = f x - (n:ℤ)*a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := hu.zsmul (n:ℤ) x
      rw [delta_apply,ih] at e
      rw [Nat.cast_succ,add_zsmul,one_zsmul,← add_assoc]
      change _ - _ = a at e
      linarith
  have he := h (B+B+1)
  have hx := hB x
  have hy := hB (x+((↑(B+B+1:ℕ)):ℤ) • u)
  have ha : a = 0 := by
    have h1 : -(B:ℤ) ≤ f x ∧ f x ≤ B := by omega
    have h2 : -(B:ℤ) ≤ f (x+((↑(B+B+1:ℕ)):ℤ) • u) ∧
        f (x+((↑(B+B+1:ℕ)):ℤ) • u) ≤ B := by omega
    rw [he] at h2
    push_cast at h2
    rcases lt_trichotomy a 0 with hn|hz|hp
    · have h3 : a ≤ -1 := by omega
      nlinarith
    · exact hz
    · have h3 : 1 ≤ a := by omega
      nlinarith
  unfold a at ha
  rw [delta_apply,sub_eq_zero] at ha
  exact ha.symm

theorem common_collapse (hb : Limited f) (huv : Invariant (act (delta v) f) u)
    {w : Plane} (a b : ℤ) (ha : a • u = w) (hb' : b • v = w) : Invariant f w := by
  have he := huv.zsmul a
  rw [ha,invariant_iff,act_product,mul_comm,← act_product,← invariant_iff] at he
  apply square_period hb
  simpa only [hb'] using he.zsmul b

end PlanarTiling.Shift
