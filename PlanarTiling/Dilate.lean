import PlanarTiling.Plane
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic

/-! Simultaneous dilation of several masks with matching cross terms.
The extra coordinate turns cyclic invariance into commutativity. -/
noncomputable section
namespace PlanarTiling.Dilate
open Finset
variable {p : ℕ}

theorem end_frobenius [Fact (Nat.Prime p)] {ι V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (f : ι → Module.End (ZMod p) V) (hc : ∀ i j, Commute (f i) (f j)) (s : Finset ι) :
    (∑ i ∈ s, f i)^p = ∑ i ∈ s, (f i)^p := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hz : (p : Module.End (ZMod p) V) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (Module.End (ZMod p) V)),
      ZMod.natCast_self,map_zero]
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert i s hi ih =>
    have h := Commute.sum_right s f (f i) (fun j _ => hc i j)
    rw [sum_insert hi,sum_insert hi,h.add_pow_prime_eq hp,hz,zero_mul,add_zero,ih]

theorem fermat [Fact (Nat.Prime p)] {m : ℕ} (hm : 0 < m) (h : m < p) :
    (m:ZMod p)^(p-1) = 1 := by
  have hp : Nat.Prime p := Fact.out
  have hu : IsUnit (m:ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr
    (hp.coprime_iff_not_dvd.mpr (fun he => h.not_ge (Nat.le_of_dvd hm he))).symm
  have hf (n : ℕ) : (n:ZMod p)^p = n := by
    induction n with
    | zero => simp [zero_pow hp.ne_zero]
    | succ n ih => rw [Nat.cast_succ,add_pow_char,ih,one_pow]
  apply hu.mul_right_cancel
  rw [← pow_succ,Nat.sub_add_cancel hp.pos,hf,one_mul]

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def block (T : Module.End (ZMod p) V) (g : V) : Module.End (ZMod p) (V × ZMod p) where
  toFun x := (T x.1 + x.2 • g,0)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul,Prod.mk_add_mk,add_zero]
    congr 1
    ac_rfl
  map_smul' a x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,
      Prod.smul_mk,mul_zero,smul_add,smul_eq_mul,mul_smul]

theorem commute_block {T S : Module.End (ZMod p) V} {g h : V}
    (hc : Commute T S) (he : T h = S g) : Commute (block T g) (block S h) := by
  apply LinearMap.ext
  intro x
  have hh : T (S x.1) = S (T x.1) := DFunLike.congr_fun hc.eq _
  simp only [Module.End.mul_apply,block,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,
    he,hh,zero_smul,add_zero]

theorem power_block (T : Module.End (ZMod p) V) (g : V) (n : ℕ) :
    (block T g ^ (n+1)) (0,1) = ((T^n) g,0) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [pow_succ' _ (n+1),Module.End.mul_apply,ih,pow_succ',Module.End.mul_apply]
    simp [block]

variable {ι : Type} [Fintype ι]
theorem sum_blocks (T : ι → Module.End (ZMod p) V) (g : ι → V) :
    (∑ i, block (T i) (g i)) = block (∑ i, T i) (∑ i, g i) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  apply Prod.ext <;>
    simp only [Prod.fst_sum,Prod.snd_sum,block,LinearMap.coe_mk,AddHom.coe_mk,
      LinearMap.sum_apply,smul_sum,sum_add_distrib,sum_const_zero]

theorem block_identity [Fact (Nat.Prime p)] (T : ι → Module.End (ZMod p) V) (g : ι → V)
    (hc : ∀ i j, Commute (T i) (T j)) (he : ∀ i j, T i (g j) = T j (g i)) :
    (∑ i, (T i ^ (p-1)) (g i)) = ((∑ i, T i)^(p-1)) (∑ i, g i) := by
  have h := end_frobenius (fun i => block (T i) (g i))
    (fun i j => commute_block (hc i j) (he i j)) univ
  rw [sum_blocks] at h
  have e := DFunLike.congr_fun h (0,1)
  have hp : Nat.Prime p := Fact.out
  have lift (A : Module.End (ZMod p) V) (x : V) :
      (block A x ^ p) (0,1) = ((A^(p-1)) x,0) := by
    simpa only [Nat.sub_add_cancel hp.pos] using power_block A x (p-1)
  rw [LinearMap.sum_apply] at e
  simpa only [Prod.fst_sum,lift] using congrArg Prod.fst e.symm

omit [Fintype ι] in
theorem exchange [Fact (Nat.Prime p)] (T : ι → Module.End (ZMod p) V) (g : ι → V)
    (hc : ∀ i j, Commute (T i) (T j)) (he : ∀ i j, T i (g j) = T j (g i))
    (i j : ι) :
    (T i ^ p) ((T j ^ (p-1)) (g j)) = (T j ^ p) ((T i ^ (p-1)) (g i)) := by
  have hp : Nat.Prime p := Fact.out
  let n := p-1
  have e (i j : ι) : (T i ^ p) ((T j ^ n) (g j)) =
      (T i ^ n * T j ^ n) (T i (g j)) := by
    have h : T i (T j ^ n <| g j) = (T j ^ n) (T i (g j)) :=
      DFunLike.congr_fun ((hc i j).pow_right n).eq _
    rw [show T i ^ p = T i ^ n * T i by rw [← pow_succ];simp [n,Nat.sub_add_cancel hp.pos],
      Module.End.mul_apply,h,Module.End.mul_apply]
  rw [e i j,e j i,he i j,((hc i j).pow_pow n n).eq]

theorem preserve [Fact (Nat.Prime p)] (T : ι → Module.End (ZMod p) V) (g : ι → V)
    (hc : ∀ i j, Commute (T i) (T j)) (he : ∀ i j, T i (g j) = T j (g i))
    {m : ℕ} (hm : 0 < m) (hl : m < p) {e : V} (hg : ∑ i, g i = e)
    (ht : (∑ i, T i) e = (m : ZMod p) • e) :
    ∑ i, (T i ^ (p-1)) (g i) = e := by
  have h (n : ℕ) : ((∑ i, T i)^n) e = (m : ZMod p)^n • e := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,ht,smul_smul,pow_succ]
  rw [block_identity T g hc he,hg,h,fermat hm hl,one_smul]

variable {G : Type} [AddCommGroup G] {J K : Type} [Fintype J] [Fintype K]

def shift (p : ℕ) (d : G) : Module.End (ZMod p) (G → ZMod p) where
  toFun f x := f (x-d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_add (a b : G) : shift p a * shift p b = shift p (a+b) := by
  apply LinearMap.ext
  intro f
  funext x
  change f (x-a-b) = f (x-(a+b))
  rw [sub_add_eq_sub_sub]

theorem shift_power (a : G) (n : ℕ) : shift p a ^ n = shift p (n • a) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    apply LinearMap.ext
    intro f
    funext x
    change f x = f (x-0)
    rw [sub_zero]
  | succ n ih => rw [pow_succ,ih,shift_add,succ_nsmul]

theorem shift_comm (a b : G) : Commute (shift p a) (shift p b) :=
  show shift p a * shift p b = shift p b * shift p a by rw [shift_add,shift_add,add_comm]

def op (p : ℕ) (d : J → G) : Module.End (ZMod p) (G → ZMod p) :=
  ∑ j, shift p (d j)

theorem op_comm (d : J → G) (e : K → G) : Commute (op p d) (op p e) :=
  Commute.sum_left _ _ _ (fun _ _ => Commute.sum_right _ _ _ (fun _ _ => shift_comm _ _))

theorem op_prime [Fact (Nat.Prime p)] (d : J → G) :
    op p (fun j => p • d j) = op p d ^ p := by
  unfold op
  rw [end_frobenius _ (fun _ _ => shift_comm _ _)]
  simp only [shift_power]

def count (d : J → G) (f : G → ℕ) (x : G) := ∑ j, f (x-d j)

def reduce (p : ℕ) (f : G → ℕ) (x : G) : ZMod p := f x

theorem op_count (d : J → G) (f : G → ℕ) :
    op p d (reduce p f) = reduce p (count d f) := by
  funext x
  simp only [op,LinearMap.sum_apply,Finset.sum_apply,shift,LinearMap.coe_mk,AddHom.coe_mk,
    reduce,count,Nat.cast_sum]

theorem count_le (d : J → G) (f : G → ℕ) (hf : ∀ x, f x ≤ 1) (x : G) :
    count d f x ≤ Fintype.card J := by
  simpa only [count,sum_const,card_univ,smul_eq_mul,mul_one] using
    sum_le_sum (s := (univ : Finset J)) (fun j _ => hf (x-d j))

theorem reduce_eq [Fact (Nat.Prime p)] {m n : ℕ} (hm : m < p) (hn : n < p)
    (e : (m : ZMod p) = (n : ZMod p)) : m = n := by
  simpa only [ZMod.val_natCast_of_lt hm,ZMod.val_natCast_of_lt hn] using congrArg ZMod.val e

variable {D : ι → Type} [∀ i, Fintype (D i)] {d : ∀ i, D i → G} {f : ι → G → ℕ}

structure Balanced (d : ∀ i, D i → G) (f : ι → G → ℕ) : Prop where
  bit : ∀ i x, f i x ≤ 1
  cover : ∀ x, ∑ i, count (d i) (f i) x = 1
  mix : ∀ i j, count (d i) (count (d j) (f j)) = count (d j) (count (d i) (f i))

def size (D : ι → Type) [∀ i, Fintype (D i)] := ∑ i, Fintype.card (D i)

theorem size_bound (b : ∀ i, D i → G) (hf : ∀ i x, f i x ≤ 1) (x : G) :
    ∑ i, count (b i) (f i) x ≤ size D :=
  sum_le_sum fun i _ => count_le (b i) (f i) (hf i) x

theorem prime_step [Fact (Nat.Prime p)] (h : Balanced d f) (hl : size D < p) :
    Balanced (fun i j => p • d i j) f := by
  let T := fun i => op p (d i)
  let g := fun i => reduce p (count (d i) (f i))
  let b : ∀ i, D i → G := fun i j => p • d i j
  have hp : Nat.Prime p := Fact.out
  have hm : 0 < size D := by
    have hm := size_bound d h.bit 0
    rwa [h.cover] at hm
  have hc : ∀ i j, Commute (T i) (T j) := fun i j => op_comm (d i) (d j)
  have he : ∀ i j, T i (g j) = T j (g i) := by
    intro i j
    dsimp [T,g]
    rw [op_count,op_count,h.mix]
  have hg : ∑ i, g i = (1 : G → ZMod p) := by
    funext x
    simp only [g,Finset.sum_apply,reduce,← Nat.cast_sum,h.cover,Nat.cast_one,Pi.one_apply]
  have ht : (∑ i,T i) 1 = (size D : ZMod p) • (1 : G → ZMod p) := by
    funext x
    simp [T,op,LinearMap.sum_apply,Finset.sum_apply,shift,size]
  have hb (i : ι) : reduce p (count (b i) (f i)) = (T i ^ (p-1)) (g i) := by
    dsimp [b,T,g]
    rw [← op_count,← op_count,op_prime,← Module.End.mul_apply,← pow_succ,Nat.sub_add_cancel hp.pos]
  have hcov (x : G) : ∑ i, count (b i) (f i) x = 1 := by
    have hs := preserve T g hc he hm hl hg ht
    simp only [← hb] at hs
    apply reduce_eq ((size_bound b h.bit x).trans_lt hl) hp.one_lt
    simpa only [Finset.sum_apply,reduce,Nat.cast_sum,Nat.cast_one,Pi.one_apply] using congrFun hs x
  refine ⟨h.bit,hcov,?_⟩
  intro i j
  have hg' (i : ι) (x : G) : count (b i) (f i) x ≤ 1 :=
    (single_le_sum (f := fun k => count (b k) (f k) x) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (hcov x).le
  have hu (i j : ι) (x : G) : count (b i) (count (b j) (f j)) x < p := by
    have hi : Fintype.card (D i) ≤ size D :=
      single_le_sum (f := fun k => Fintype.card (D k)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (count_le (b i) _ (hg' j) x).trans_lt (hi.trans_lt hl)
  have hv (i j : ι) : reduce p (count (b i) (count (b j) (f j))) =
      (T i ^ p) ((T j ^ (p-1)) (g j)) := by
    rw [← op_count,hb]
    exact congrArg (fun S : Module.End (ZMod p) (G → ZMod p) => S ((T j ^ (p-1)) (g j)))
      (op_prime (d i))
  funext x
  apply reduce_eq (hu i j x) (hu j i x)
  exact congrFun ((hv i j).trans ((exchange T g hc he i j).trans (hv j i).symm)) x

theorem composite_step (h : Balanced d f) {n : ℕ} (hn : 0 < n)
    (hp : ∀ p : ℕ, Nat.Prime p → p ∣ n → size D < p) :
    Balanced (fun i j => n • d i j) f := by
  induction n using Nat.recOnMul generalizing d with
  | zero => exact (lt_irrefl _ hn).elim
  | one => simpa only [one_smul] using h
  | prime n hprime =>
    letI : Fact (Nat.Prime n) := ⟨hprime⟩
    exact prime_step h (hp n hprime (dvd_refl n))
  | mul a b iha ihb =>
    have hb := ihb h (Nat.pos_of_mul_pos_left hn)
      (fun p hp' hd => hp p hp' (dvd_mul_of_dvd_right hd a))
    have ha := iha hb (Nat.pos_of_mul_pos_right hn)
      (fun p hp' hd => hp p hp' (dvd_mul_of_dvd_left hd b))
    simpa only [mul_smul] using ha

theorem progression_step (h : Balanced d f) (k : ℕ) :
    Balanced (fun i j => (1 + k * (size D).factorial) • d i j) f := by
  refine composite_step h (by omega) ?_
  intro p hp hd
  by_contra! hle
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) k)).mpr hd)

end PlanarTiling.Dilate
