import PlanarTiling.ExactBoard
import PlanarTiling.RateClasses

/-!
# Fixed coverage on a finite union of integer lattice cosets

Lemma 7.1, for a general periodic target. Functions on the sites are
extended by zero. In the notation of the paper, the steps in the
difference product are negated because the library uses forward
differences. The set of permitted sites is specified by local finiteness
and invariance under the standard integer lattice.

The initial projections and final endpoint sampling follow the library's
binary-target argument. Here the incidence sums may be arbitrary
integers. Between these two stages we give a different proof.

* Retract both coordinates to rational numbers, fixing the rationals.
  Clear denominators so that the resulting shifts are shared by all
  directions. Along a row their transverse components coincide.
* Pull back the binary weights and the directional projections together.
  Each incidence sum stays fixed by the row identities. The leading
  constant difference of order k of a phase is multiplied by λ^k.
* For λ = 1 + q n², a leading coefficient of infinite order can be
  sent to zero in a compact limit. Every torsion coefficient retains
  a bound on its order. There are only finitely many representatives.
* After a common change of step the difference order drops. Repeat
  until phases are periodic and only the two endpoint values can vary.

The main entry point is `PlanarTiling.Average.General.fixedRegion`.
-/

/-! ## Incidence boards and directional averages with arbitrary integer targets -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift
open scoped Pointwise

structure Board where
  E : Region
  Ω : Region
  G : Config
  sites_local : LocFinite E
  tile_bound : Bornology.IsBounded Ω
  tile_point : Ω.Nonempty

namespace Board

variable (C : Board)

def allowed : AddSubgroup Plane where
  carrier := {d | Period C.E d ∧ Invariant C.G d}
  zero_mem' := ⟨by simp [Period],by simp [Invariant]⟩
  add_mem' := fun h k => ⟨h.1.add k.1,h.2.add k.2⟩
  neg_mem' := fun h => ⟨h.1.neg,h.2.neg⟩

def sites (x : Plane) : Finset Plane :=
  (C.sites_local _ ((finite_singleton x).isBounded.sub C.tile_bound)).toFinset

def row (x u : Plane) (t : ℝ) : Finset Plane :=
  (C.sites x).filter (fun a => areaMap u a = t)

def Meets (f : Weight) : Prop :=
  ∀ (x z : Plane), z ∈ C.allowed → ∑ a ∈ C.sites x, f (a+z) = (C.G x : ℝ)

def RowStable (u d : Plane) (f : Weight) : Prop :=
  ∀ x t z, z ∈ C.allowed →
    ∑ a ∈ C.row x u t, f (a+z+d) = ∑ a ∈ C.row x u t, f (a+z)

variable {C} {x a z u d : Plane} {B : Config} {t : ℝ}

theorem site_iff : a ∈ C.sites x ↔ a ∈ C.E ∧ x-a ∈ C.Ω := by
  rw [sites,Finite.mem_toFinset]
  constructor
  · rintro ⟨ha,b,hb,y,hy,rfl⟩
    rw [mem_singleton_iff] at hb
    subst b
    exact ⟨ha,by rwa [sub_sub_cancel]⟩
  · exact fun h => ⟨h.1,x,rfl,x-a,h.2,sub_sub_cancel _ _⟩

theorem row_iff : a ∈ C.row x u t ↔ a ∈ C.sites x ∧ areaMap u a = t :=
  Finset.mem_filter

theorem support_move (hs : support B ⊆ C.E) (hz : z ∈ C.allowed) :
    support (move B z) ⊆ C.E := fun a ha => (hz.1 a).mpr (hs ha)

theorem support_delta (hs : support B ⊆ C.E) (hz : z ∈ C.allowed) :
    support (act (delta z) B) ⊆ C.E := by
  intro a ha
  by_contra hn
  have he : B a = 0 := notMem_support.mp (fun h => hn (hs h))
  have hf : B (a+z) = 0 := notMem_support.mp (fun h => hn ((hz.1 a).mpr (hs h)))
  exact ha (by rw [delta_apply,he,hf,sub_self])

theorem support_piece (hs : support B ⊆ C.E) {s : Finset Plane} {w : Plane → Plane}
    (hw : ∀ j ∈ s, w j ∈ C.allowed) : support (Shift.piece B s w) ⊆ C.E := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty]
  | @insert j s hj ih =>
    rw [piece_insert _ _ hj]
    exact support_delta (ih fun k hk => hw k (Finset.mem_insert_of_mem hk))
      (hw j (Finset.mem_insert_self _ _))

theorem restrict_sites (hs : support B ⊆ C.E) (x : Plane) :
    support (fun a => B a * lamp C.Ω (x-a)) ⊆ (C.sites x : Region) := by
  intro a ha
  apply site_iff.mpr
  refine ⟨hs (left_ne_zero_of_mul ha),?_⟩
  rw [← lamp_support C.Ω]
  exact right_ne_zero_of_mul ha

theorem conv_sites (hs : support B ⊆ C.E) (x : Plane) :
    conv (lamp C.Ω) B x = ∑ a ∈ C.sites x, B a := by
  rw [conv,finsum_eq_sum_of_support_subset _ (restrict_sites hs x)]
  exact Finset.sum_congr rfl fun _ ha => by rw [lamp_on (site_iff.mp ha).2,mul_one]

theorem row_sites (hs : support B ⊆ C.E) (x u : Plane) (t : ℝ) :
    rowPart u (lamp C.Ω) B t x = ∑ a ∈ C.row x u t, B a := by
  rw [rowPart,fiberSum_restrict (restrict_sites hs x),row,Finset.sum_filter]
  refine Finset.sum_congr rfl fun _ ha => ?_
  rw [lamp_on (site_iff.mp ha).2,mul_one]

theorem meets_of_eq (hs : support B ⊆ C.E) (he : conv (lamp C.Ω) B = C.G) :
    C.Meets (realOf B) := by
  intro x z hz
  have h := conv_sites (support_move hs hz) x
  have h1 : conv (lamp C.Ω) (move B z) x = C.G x :=
    (conv_shift _ _ z x).trans (by rw [he,hz.2 x])
  rw [h] at h1
  simp only [realOf,← Int.cast_sum]
  exact congrArg Int.cast h1

end Board
end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Set Function Shift
variable {C : Board} {B : Config} {f : Weight} {u d z : Plane} {k : ℕ}

theorem Board.Meets.project (h : C.Meets f) (hb : Bdd f) (hu : u ∈ C.allowed) :
    C.Meets (Average.project u f) := by
  intro x z hz
  have he (n : ℤ) : ∑ a ∈ C.sites x, trace f (a+z) u n = (C.G x : ℝ) := by
    simpa only [trace,add_assoc] using h x _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hu n))
  have hh := mean_sum (C.sites x) (u := fun a => trace f (a+z) u) (fun _ _ => hb.trace _ _)
  rw [funext he,mean_const] at hh
  exact hh.symm

theorem Board.row_from_int (hs : support B ⊆ C.E) (hd : d ∈ C.allowed)
    (hr : RowInvariant u (lamp C.Ω) B d) : C.RowStable u d (realOf B) := by
  intro x t z hz
  have hs' := Board.support_move hs hd
  have h1 := C.row_sites (Board.support_move hs' hz) x u t
  have h2 := C.row_sites (Board.support_move hs hz) x u t
  have he (M : Config) : rowPart u (lamp C.Ω) (move M z) t x =
      rowPart u (lamp C.Ω) M (t+areaMap u z) (x+z) := rowPart_move _ _ _ _ _ _
  rw [he,hr] at h1
  rw [he] at h2
  simp only [realOf,← Int.cast_sum]
  exact congrArg Int.cast (h1.symm.trans h2)

theorem Board.RowStable.period (h : C.RowStable u d f) (hd : d ∈ C.allowed)
    (x : Plane) (t : ℝ) (hz : z ∈ C.allowed) (n : ℤ) :
    ∑ a ∈ C.row x u t, f (a+z+n • d) = ∑ a ∈ C.row x u t, f (a+z) := by
  have hp : Periodic (fun i : ℤ => ∑ a ∈ C.row x u t, f (a+z+i • d)) 1 := by
    intro i
    simpa only [add_smul,one_zsmul,add_assoc] using
      h x t _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hd i))
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one,zero_smul,add_zero] using hp.zsmul_eq n

theorem Board.RowStable.nsmul (h : C.RowStable u d f) (hd : d ∈ C.allowed)
    (m : ℕ) : C.RowStable u (m • d) f := by
  intro x t z hz
  simpa only [natCast_zsmul] using h.period hd x t hz (m:ℤ)

theorem drop_sum {ι : Type*} (s : Finset ι) (g : ι → Series) (k : ℕ) :
    drop1^[k] (fun n => ∑ i ∈ s, g i n) = fun n => ∑ i ∈ s, drop1^[k] (g i) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext n
    simp only [iterate_succ_apply',ih,drop1,Finset.sum_sub_distrib]

theorem Board.RowStable.lower {m : ℕ} (h : C.RowStable u (m • d) ((fall d)^[k] f))
    (hd : d ∈ C.allowed) (hb : Bdd f) : C.RowStable u (m • d) f := by
  intro x t z hz
  let H := fun a => trace f (a+z) d
  have he : Periodic (drop1^[k] (fun n => ∑ a ∈ C.row x u t, H a n)) (m:ℤ) := by
    rw [drop_sum]
    intro n
    have ht := h x t _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hd n))
    have htr (a : Plane) : drop1^[k] (H a) = trace ((fall d)^[k] f) (a+z) d :=
      ((fall_trace (a+z) d).iterate_right k f).symm
    simpa only [htr,trace,add_smul,natCast_zsmul,add_assoc] using ht
  have hh := drop_periodic (Bdd.sum (C.row x u t) (f := H) (fun _ _ => hb.trace _ _)) he 0
  simpa only [H,trace,zero_add,natCast_zsmul,zero_smul,add_zero] using hh

end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Set Function Shift

structure Pattern (C : Board) where
  B : Config
  s : Finset Plane
  v : Plane → Plane
  d : Plane
  binary : Binary B
  sites : support B ⊆ C.E
  exact_cover : conv (lamp C.Ω) B = C.G
  kill : Shift.piece B s v = 0
  allowed : ∀ i ∈ s, v i ∈ C.allowed
  permitted : d ∈ C.allowed
  shared : Shared s v d
  transversal : ∀ i ∈ s, areaMap (v i) d ≠ 0
  independent : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0

variable {C : Board} {B : Config} {s : Finset Plane} {w : Plane → Plane} {d : Plane}

theorem Board.lamp_bounded (C : Board) : Bornology.IsBounded (support (lamp C.Ω)) := by
  rw [lamp_support]
  exact C.tile_bound

theorem Board.conv_piece (hs : support B ⊆ C.E) (he : conv (lamp C.Ω) B = C.G)
    (hw : ∀ j ∈ s, w j ∈ C.allowed) (hd : d ∈ C.allowed) :
    Invariant (conv (lamp C.Ω) (Shift.piece B s w)) d := by
  induction s using Finset.induction_on with
  | empty => rw [piece_empty,he]; exact hd.2
  | @insert i s hi ih =>
    have ht (j : Plane) (hj : j ∈ s) := hw j (Finset.mem_insert_of_mem hj)
    have hz := hw i (Finset.mem_insert_self _ _)
    have hh := Board.support_piece hs ht
    let M := Shift.piece B s w
    have eq : act (delta (w i)) M = M - move M (w i) := funext (delta_apply _ _)
    have hl : LocFinite (support M) := C.sites_local.mono hh
    have hj : LocFinite (support (move M (w i))) := C.sites_local.mono (Board.support_move hh hz)
    rw [piece_insert _ _ hi,eq]
    intro x
    have hx (y : Plane) : conv (lamp C.Ω) (move M (w i)) y = conv (lamp C.Ω) M (y+w i) :=
      conv_shift _ _ _ _
    rw [conv_sub C.lamp_bounded hl hj,conv_sub C.lamp_bounded hl hj,hx,hx,
      add_right_comm x d,ih ht (x+w i),ih ht x]

namespace Pattern
variable (P : Pattern C) {i : Plane}

def h (i : Plane) : Weight := project (P.v i) (realOf P.B)

theorem bdd : Bdd (realOf P.B) := Bdd.realOf P.binary.limited

theorem h_bdd (i : Plane) : Bdd (P.h i) := P.bdd.project _

theorem h_range (i x : Plane) : P.h i x ∈ Icc (0:ℝ) 1 := by
  apply (mean_bound (f := trace (realOf P.B) x (P.v i)) _).1
  intro n
  rcases P.binary (x+n • P.v i) with he|he <;> simp only [trace,realOf,he] <;> norm_num

theorem h_period (i : Plane) : Periodic (P.h i) (P.v i) := project_period P.bdd _

theorem h_support (hi : i ∈ P.s) : support (P.h i) ⊆ C.E := by
  intro x hx
  by_contra hn
  have he : trace (realOf P.B) x (P.v i) = fun _ => 0 := by
    funext n
    have h0 : P.B (x+n • P.v i) = 0 :=
      notMem_support.mp fun h => hn (((P.allowed i hi).1.int_mul n x).mpr (P.sites h))
    simp only [trace,realOf,h0,Int.cast_zero]
  exact hx (by rw [h,project,he,mean_const])

theorem meets (hi : i ∈ P.s) : C.Meets (P.h i) :=
  (Board.meets_of_eq P.sites P.exact_cover).project P.bdd (P.allowed i hi)

theorem step_ne (hi : i ∈ P.s) : P.v i ≠ 0 := by
  intro h
  apply P.transversal i hi
  rw [h]
  change det 0 P.d = 0
  simp [det]

theorem aligned_allowed (hw : Aligned (P.s.erase i) P.v w (P.v i) d) :
    ∀ j ∈ P.s.erase i, w j ∈ C.allowed := by
  intro j hj
  obtain ⟨a,ha⟩ := hw.mult j hj
  rw [ha]
  exact C.allowed.zsmul_mem (P.allowed j (Finset.mem_of_mem_erase hj)) a

end Pattern
end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Set Function Shift
namespace Pattern
variable {C : Board} (P : Pattern C) {i : Plane}

theorem higher (hi : i ∈ P.s) {d : Plane} {w : Plane → Plane}
    (ha : Aligned (P.s.erase i) P.v w (P.v i) d) (x : Plane) (n : ℤ) :
    drop1^[(P.s.erase i).card] (trace (P.h i) x d) n =
      realOf (Shift.piece P.B (P.s.erase i) w) (x+n • d) := by
  have he := (fall_trace x d).iterate_right (P.s.erase i).card (P.h i)
  rw [← he]
  unfold h
  rw [ha.identity hi P.kill P.binary.limited]
  rfl

theorem polynomial (hi : i ∈ P.s) (x : Plane) :
    Phase.deriv^[(P.s.erase i).card] (phase (trace (P.h i) x P.d)) = 0 := by
  obtain ⟨w,hw⟩ := P.shared.align hi
  apply phase_drop
  funext n
  rw [phase,P.higher hi hw,realOf,Phase.frac_int]
  rfl

theorem row_period (hi : i ∈ P.s) :
    ∃ m : ℕ, 0 < m ∧ C.RowStable (P.v i) (m • P.d) (P.h i) := by
  obtain ⟨w,hw⟩ := P.shared.align hi
  let M := Shift.piece P.B (P.s.erase i) w
  have hs : support M ⊆ C.E := Board.support_piece P.sites (P.aligned_allowed hw)
  have hx : Axial (P.v i) M :=
    ⟨P.step_ne hi,piece_dilate_inv hi P.kill hw.mult,C.sites_local.mono hs⟩
  have hm : Limited M := P.binary.limited.act _
  have hz : Invariant (conv (lamp C.Ω) M) P.d :=
    Board.conv_piece P.sites P.exact_cover (P.aligned_allowed hw) P.permitted
  have ht (n : ℕ) := Board.support_move hs (C.allowed.nsmul_mem P.permitted n)
  obtain ⟨m,hp,hrow⟩ := hx.repeated_rows hm C.lamp_bounded (show Limited _ from
    ⟨1,lamp_bound C.Ω⟩) hz C.sites_local ht
  refine ⟨m,hp,Board.RowStable.lower (k := (P.s.erase i).card) ?_ P.permitted (P.h_bdd i)⟩
  unfold h
  rw [hw.identity hi P.kill P.binary.limited]
  exact Board.row_from_int hs (C.allowed.nsmul_mem P.permitted _) hrow

end Pattern
end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Corner
variable {C : Board} {v : Plane → Plane} {d u w : Plane} {s : Finset Plane}

theorem Board.index (h : C.E.Nonempty) (hu : u ∈ C.allowed) (hw : w ∈ C.allowed)
    (hp : d ∈ C.allowed) (hd : det u w ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m • d ∈ lattice u w := by
  have hr : Residues (spanL u w) C.E := by
    refine ⟨_,C.sites_local _ (domain_bdd u w),fun x hx => ?_⟩
    obtain ⟨y,hy,a,b,rfl⟩ := domain_rep hd hu.1 hw.1 hx
    exact ⟨y,hy,a,b,by abel⟩
  obtain ⟨x,hx⟩ := h
  apply hr.line_multiple (x := x)
  rintro _ ⟨k,rfl⟩
  exact (hp.1.int_mul k x).mp hx

theorem Board.pairs (h : C.E.Nonempty) (hv : ∀ i ∈ s, v i ∈ C.allowed)
    (hn : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0) (hd : d ∈ C.allowed) :
    ∃ m : ℕ, 0 < m ∧ Shared s v (m • d) := by
  let E := fun i j (m : ℕ) => j ≠ i → m • d ∈ lattice (v i) (v j)
  have hmul (i j : Plane) (n k : ℕ) (he : E i j n) : E i j (k*n) := by
    intro hne
    rw [mul_smul]
    exact (spanL _ _).nsmul_mem (he hne) k
  apply simultaneously s (fun i m => ∀ j ∈ s, E i j m)
  · intro i hi
    apply simultaneously s (E i) _ (fun j _ => hmul i j)
    intro j hj
    by_cases he : j = i
    · exact ⟨1,one_pos,fun h => (h he).elim⟩
    obtain ⟨m,hm,hh⟩ := Board.index h (hv _ hi) (hv _ hj) hd (hn i hi j hj he)
    exact ⟨m,hm,fun _ => hh⟩
  exact fun i _ m k he j hj => hmul _ _ _ _ (he j hj)

end PlanarTiling.Average.General
end

/-! ## Periodic sampling once all phases are constant along the transverse step -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift

structure Filling (C : Board) (s : Finset Plane) (v : Plane → Plane)
    (d : Plane) (b : Weight) (H : Plane → Weight) : Prop where
  binary : ∀ x, Bit (b x)
  sites : support b ⊆ C.E
  meets : C.Meets b
  step : ∀ i ∈ s, v i ∈ C.allowed
  transverse : ∀ i ∈ s, areaMap (v i) d ≠ 0
  permit : d ∈ C.allowed
  shared : Shared s v d
  band : ∀ i ∈ s, ∀ x, H i x ∈ Icc (0:ℝ) 1
  grid : ∀ i ∈ s, support (H i) ⊆ C.E
  along : ∀ i ∈ s, Periodic (H i) (v i)
  modulo : ∀ i ∈ s, Periodic (fun x => Phase.frac (H i x)) d
  rows : ∀ i ∈ s, C.RowStable (v i) d (H i)
  variation : ∀ e, Shared s v e → ∀ x,
    b (x+e) - b x = ∑ i ∈ s, (H i (x+e) - H i x)

variable {C : Board} {s : Finset Plane} {v : Plane → Plane}
    {d : Plane} {b : Weight} {H : Plane → Weight}

namespace Filling
variable (F : Filling C s v d b H) {i : Plane}

include F in
theorem values (hi : i ∈ s) : (range (H i)).Finite := by
  have hs := C.sites_local _ (domain_bdd (v i) d)
  apply (((hs.image (H i)).insert 0).insert 1).subset
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ C.E
  · obtain ⟨y,hy,a,n,rfl⟩ :=
      domain_rep (F.transverse i hi) (F.step _ hi).1 F.permit.1 hx
    have he : Phase.frac (H i (y+a • v i+n • d)) = Phase.frac (H i y) :=
      ((F.modulo i hi).zsmul n _).trans (congrArg Phase.frac ((F.along i hi).zsmul a y))
    by_cases hh : H i (y+a • v i+n • d) = H i y
    · rw [hh]
      exact Or.inr (Or.inr ⟨y,hy,rfl⟩)
    rcases (frac_endpoints (F.band _ hi _) (F.band _ hi _) he hh).1 with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  exact Or.inr (Or.inl (notMem_support.mp (fun h => hx (F.grid _ hi h))))

end Filling
end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter

namespace Filling
variable {C : Board} {s : Finset Plane} {v : Plane → Plane}
    {d x e i : Plane} {b : Weight} {H : Plane → Weight}
    (F : Filling C s v d b H)

include F

theorem project_identity (hi : i ∈ s) (he : Shared s v e) (x : Plane) :
    project (v i) b (x+e) - project (v i) b x = H i (x+e) - H i x := by
  have hb := bdd_unit (fun x => (F.binary x).unit)
  have hh (j : Plane) (hj : j ∈ s) := bdd_unit (F.band j hj)
  let U := fun j n => trace (H j) (x+e) (v i) n - trace (H j) x (v i) n
  have hdiff : (fun n => trace b (x+e) (v i) n - trace b x (v i) n) =
      fun n => ∑ j ∈ s, U j n := by
    funext n
    simp only [trace,U,add_right_comm x e]
    exact F.variation e he _
  have hd j hj : Bdd (U j) := ((hh j hj).trace _ _).sub ((hh j hj).trace _ _)
  have hmean j hj : mean (U j) = project (v i) (H j) (x+e) - project (v i) (H j) x :=
    mean_sub ((hh j hj).trace _ _) ((hh j hj).trace _ _)
  unfold project
  rw [← mean_sub (hb.trace _ _) (hb.trace _ _),hdiff,mean_sum s hd,Finset.sum_eq_single_of_mem i hi]
  · rw [hmean i hi,project_fixed (F.along i hi)]
  intro j hj hne
  have hp := period_span (project_period (hh _ hj) (v i)) (project_keep (F.along _ hj) (v i))
    (he i hi j hj hne)
  rw [hmean j hj,hp x,sub_self]

theorem projection_bound (u p : Plane) :
    project u b p ∈ Icc (0:ℝ) 1 :=
  (mean_bound (f := trace b p u) (fun _ => (F.binary _).unit)).1

theorem extreme (hi : i ∈ s) {n : ℤ} (hne : H i (x+n • d) ≠ H i x) :
    Bit (H i x) ∧ project (v i) b x = H i x := by
  have hh := frac_endpoints (F.band i hi _) (F.band i hi _)
    ((F.modulo i hi).zsmul n x) hne
  have h := F.project_identity hi (F.shared.zsmul n) x
  have h1 := F.projection_bound (v i) (x+n • d)
  have h2 := F.projection_bound (v i) x
  refine ⟨hh.2,?_⟩
  rcases hh with ⟨h3|h3,h4|h4⟩ <;> first
    | exact (hne (h3.trans h4.symm)).elim
    | linarith [h1.1,h1.2,h2.1,h2.2]

theorem match_limit (hi : i ∈ s) {n : ℤ} (hne : H i (x+n • d) ≠ H i x)
    {l : Ultrafilter ℤ} (hl : ∀ f, Sparse f → ∀ᶠ m in (l : Filter ℤ), f m = 0) :
    ∀ᶠ m in (l : Filter ℤ), b (x+m • v i) = H i x := by
  obtain ⟨hx,he⟩ := F.extreme hi hne
  have hb := (bdd_unit (fun t => (F.binary t).unit)).trace x (v i)
  rcases hx with h|h
  · rw [h] at he ⊢
    apply hl (trace b x (v i))
    refine ⟨hb,he,fun m => ?_⟩
    exact (F.binary _).imp id (fun hk => hk.ge)
  rw [h] at he ⊢
  let g : Series := fun m => 1 - trace b x (v i) m
  have hg : Sparse g := by
    refine ⟨(Bdd.const 1).sub hb,?_,fun m => ?_⟩
    · unfold g
      rw [mean_sub (Bdd.const 1) hb,mean_const,show mean _ = _ from he,sub_self]
    rcases F.binary (x+m • v i) with ht|ht <;> simp only [g,trace,ht] <;> norm_num
  exact (hl _ hg).mono fun _ hm => (sub_eq_zero.mp hm).symm

end Filling
end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Filter Shift

def Agrees (l : Filter ℤ) (u : Plane) (f g : Weight) : Prop :=
  ∀ x, ∀ᶠ n in l, f (x+n • u) = g x

variable {l : Filter ℤ} {u d : Plane} {C : Board} {f g : Weight}

theorem agree_exists (hf : (range f).Finite) (l : Ultrafilter ℤ) (u : Plane) :
    ∃ g, Agrees l u f g := by
  have h (x : Plane) := eventually_constant hf l (trace f x u) (fun _ => mem_range_self _)
  choose g hg using h
  exact ⟨g,hg⟩

theorem Agrees.sum (h : Agrees l u f g) (s : Finset Plane) (z : Plane) :
    ∀ᶠ n in l, ∑ a ∈ s, f (a+z+n • u) = ∑ a ∈ s, g (a+z) := by
  have he : ∀ᶠ n in l, ∀ a ∈ s, f (a+z+n • u) = g (a+z) :=
    s.finite_toSet.eventually_all.mpr fun _ _ => h _
  exact he.mono fun _ hn => Finset.sum_congr rfl hn

namespace Agrees
variable [l.NeBot] (h : Agrees l u f g)
include h

theorem support_subset (hs : support f ⊆ C.E) (hu : u ∈ C.allowed) : support g ⊆ C.E := by
  intro x hx
  obtain ⟨n,hn⟩ := (h x).exists
  exact (hu.1.int_mul n x).mpr (hs (show f (x+n • u) ≠ 0 by rwa [hn]))

theorem pass (A : ℝ → Prop) (ha : ∀ x, A (f x)) (x : Plane) : A (g x) := by
  obtain ⟨n,hn⟩ := (h x).exists
  exact hn ▸ ha (x+n • u)

theorem periodic {Y : Type*} (φ : ℝ → Y) (hp : Periodic (fun x => φ (f x)) d) :
    Periodic (fun x => φ (g x)) d := by
  intro x
  obtain ⟨n,h1,h2⟩ := ((h (x+d)).and (h x)).exists
  rw [add_right_comm] at h1
  simpa only [h1,h2] using hp (x+n • u)

theorem meets (hc : C.Meets f) (hu : u ∈ C.allowed) : C.Meets g := by
  intro x z hz
  obtain ⟨n,hn⟩ := (h.sum (C.sites x) z).exists
  rw [← hn]
  simpa only [add_assoc] using hc x _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hu n))

theorem rows {v : Plane} (hc : C.RowStable v d f) (hu : u ∈ C.allowed) :
    C.RowStable v d g := by
  intro x t z hz
  obtain ⟨n,h1,h2⟩ := ((h.sum (C.row x v t) (z+d)).and (h.sum (C.row x v t) z)).exists
  simp only [← add_assoc,add_right_comm _ d (n • u)] at h1
  rw [← h1,← h2]
  simpa only [add_assoc] using hc x t _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hu n))

end Agrees

variable {s : Finset Plane} {v : Plane → Plane} {b b' : Weight} {H H' : Plane → Weight}

theorem Filling.limit [l.NeBot] (F : Filling C s v d b H) (hu : u ∈ C.allowed)
    (hb : Agrees l u b b') (hh : ∀ i ∈ s, Agrees l u (H i) (H' i)) :
    Filling C s v d b' H' := by
  refine ⟨hb.pass Bit F.binary,hb.support_subset F.sites hu,hb.meets F.meets hu,F.step,
    F.transverse,F.permit,F.shared,fun i hi => (hh i hi).pass _ (F.band i hi),
    fun i hi => (hh i hi).support_subset (F.grid i hi) hu,
    fun i hi => (hh i hi).periodic id (F.along i hi),
    fun i hi => (hh i hi).periodic Phase.frac (F.modulo i hi),
    fun i hi => (hh i hi).rows (F.rows i hi) hu,?_⟩
  intro e he x
  have h (y : Plane) : ∀ᶠ n in l, ∀ i ∈ s, H i (y+n • u) = H' i y :=
    s.finite_toSet.eventually_all.mpr fun i hi => hh i hi y
  obtain ⟨n,h1,h2,h3,h4⟩ :=
    ((hb (x+e)).and ((hb x).and ((h (x+e)).and (h x)))).exists
  rw [← h1,← h2,add_right_comm,F.variation e he]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [add_right_comm,h3 _ hi,h4 _ hi]

end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Filter Shift

def Follows (d : Plane) (b f : Weight) : Prop :=
  ∀ x (k : ℤ), f (x+k • d) ≠ f x → b x = f x

variable {l : Filter ℤ} {u d : Plane} {C : Board} {f f' : Weight}
    {s t : Finset Plane} {v : Plane → Plane} {b b' : Weight} {H H' : Plane → Weight}

theorem Follows.limit [l.NeBot] (h : Follows d b f)
    (hb : Agrees l u b b') (hf : Agrees l u f f') : Follows d b' f' := by
  intro x k hne
  obtain ⟨n,h1,h2,h3⟩ := ((hb x).and ((hf x).and (hf (x+k • d)))).exists
  rw [add_right_comm] at h3
  rw [← h1,← h2]
  exact h _ k (by rwa [h3,h2])

theorem Filling.next (F : Filling C s v d b H) {i : Plane} (hi : i ∈ s) :
    ∃ c K, Filling C s v d c K ∧ Follows d c (K i) ∧
      ∀ j ∈ s, Follows d b (H j) → Follows d c (K j) := by
  obtain ⟨l,hl⟩ := zeros_realize (a := 1) one_ne_zero
  have h0 : ∀ f, Sparse f → ∀ᶠ m in (l : Filter ℤ), f m = 0 := by
    simpa only [one_mul] using hl
  have hb : (range b).Finite := by
    apply (show ({(0:ℝ),1} : Set ℝ).Finite by simp).subset
    rintro _ ⟨x,rfl⟩
    exact F.binary x
  obtain ⟨c,hc⟩ := agree_exists hb l (v i)
  have he (j : Plane) (hj : j ∈ s) := agree_exists (F.values hj) l (v i)
  choose! K hK using he
  refine ⟨c,K,F.limit (F.step _ hi) hc hK,?_,fun j hj h => h.limit hc (hK j hj)⟩
  have hi' (x : Plane) : K i x = H i x := by
    obtain ⟨m,hm⟩ := (hK i hi x).exists
    exact hm.symm.trans ((F.along i hi).zsmul m x)
  intro x k hn
  rw [hi',hi'] at hn
  obtain ⟨m,h1,h2⟩ := ((hc x).and (F.match_limit hi hn h0)).exists
  rw [hi']
  exact h1.symm.trans h2

theorem Filling.process (F : Filling C s v d b H) (ht : t ⊆ s) :
    ∃ c K, Filling C s v d c K ∧ ∀ i ∈ t, Follows d c (K i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨b,H,F,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i t hi ih =>
    have hs := Finset.insert_subset_iff.mp ht
    obtain ⟨b',K,hk,hp⟩ := ih hs.2
    obtain ⟨c,U,hc,hu,hm⟩ := hk.next hs.1
    refine ⟨c,U,hc,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|he
    · exact hu
    · exact hm _ (hs.2 he) (hp _ he)

theorem Follows.line (h : Follows d b f) {x : Plane} {n : ℤ}
    (hn : f (x+n • d) ≠ f x) (k : ℤ) : b (x+k • d) = f (x+k • d) := by
  by_cases he : f (x+k • d) = f x
  · apply h _ (n-k)
    rw [sub_zsmul,he,show x+k • d+(n • d+ -(k • d)) = x+n • d by abel]
    exact hn
  · apply h _ (-k)
    rw [neg_zsmul,add_neg_cancel_right]
    exact Ne.symm he

end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift

variable {d : Plane} {C : Board} {s : Finset Plane} {v : Plane → Plane}
    {b : Weight} {H : Plane → Weight} {i x : Plane} {n : ℤ}

def changes (d : Plane) (H : Plane → Weight) (x i : Plane) : Prop :=
  ∃ m : ℤ, H i (x+m • d) ≠ H i x

theorem Filling.unique (F : Filling C s v d b H) (h : ∀ i ∈ s, Follows d b (H i))
    (hi : i ∈ s) (hn : H i (x+n • d) ≠ H i x) :
    ∀ j ∈ s, changes d H x j → j = i := by
  classical
  let t := s.filter (changes d H x)
  let a := b (x+n • d) - b x
  have ha : a ≠ 0 := by
    unfold a
    rw [(h i hi).line hn n,h i hi x n hn]
    exact sub_ne_zero.mpr hn
  have ht : i ∈ t := Finset.mem_filter.mpr ⟨hi,n,hn⟩
  have he : a = t.card • a := by
    calc
      a = ∑ j ∈ s, (H j (x+n • d)-H j x) := F.variation _ (F.shared.zsmul n) x
      _ = ∑ j ∈ t, a := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        split
        · rename_i hchg
          obtain ⟨k,hk⟩ := hchg
          unfold a
          rw [(h j hj).line hk n,h j hj _ _ hk]
        · rename_i hh
          rw [sub_eq_zero]
          exact Classical.byContradiction (fun e => hh ⟨n,e⟩)
      _ = t.card • a := Finset.sum_const _
  have hcard : t.card = 1 := by
    rw [nsmul_eq_mul] at he
    have h1 : (t.card:ℝ) = 1 := mul_right_cancel₀ ha (he.symm.trans (one_mul a).symm)
    exact_mod_cast h1
  intro j hj hchg
  exact Finset.card_le_one.mp hcard.le j (Finset.mem_filter.mpr ⟨hj,hchg⟩ : j ∈ t) i ht

theorem Filling.bit_sample (F : Filling C s v d b H) (h : ∀ i ∈ s, Follows d b (H i))
    (x : Plane) (r : Plane → ℤ) :
    Bit (b x + ∑ i ∈ s, (H i (x+r i • d)-H i x)) := by
  by_cases he : ∃ i ∈ s, H i (x+r i • d) ≠ H i x
  · obtain ⟨i,hi,hn⟩ := he
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [← (h i hi).line hn (r i),← h i hi _ _ hn,add_sub_cancel]
      exact F.binary _
    intro j hj hne
    exact sub_eq_zero.mpr (Classical.byContradiction fun hh =>
      hne (F.unique h hi hn j hj ⟨r j,hh⟩))
  push Not at he
  rw [Finset.sum_eq_zero (fun i hi => sub_eq_zero.mpr (he i hi)),add_zero]
  exact F.binary _

end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift

def pick (u d : Plane) (f : Weight) : Weight :=
  fun x => f (x + (-⌊areaMap u x / areaMap u d⌋) • d)

variable {u d : Plane} {C : Board} {f : Weight}

theorem pick_across (hd : areaMap u d ≠ 0) (f : Weight) : Periodic (pick u d f) d := by
  intro x
  unfold pick
  rw [map_add,add_div,div_self hd,Int.floor_add_one,neg_add,add_zsmul,neg_one_smul]
  congr 1
  abel

theorem pick_along (hp : Periodic f u) (d : Plane) : Periodic (pick u d f) u := by
  intro x
  rw [pick,map_add,area_self,add_zero,add_right_comm,hp _]
  rfl

theorem Board.RowStable.pick_eq (h : C.RowStable u d f) (hd : d ∈ C.allowed) (x : Plane) :
    ∑ a ∈ C.sites x, pick u d f a = ∑ a ∈ C.sites x, f a := by
  have hh (a : Plane) (ha : a ∈ C.sites x) :
      areaMap u a ∈ (C.sites x).image (areaMap u) := Finset.mem_image_of_mem _ ha
  rw [← Finset.sum_fiberwise_of_maps_to hh,← Finset.sum_fiberwise_of_maps_to hh f]
  apply Finset.sum_congr rfl
  intro t _
  have he := h.period hd x t C.allowed.zero_mem (-⌊t / areaMap u d⌋)
  simp only [add_zero] at he
  apply Eq.trans _ he
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [pick,(Finset.mem_filter.mp ha).2]

theorem pick_supported (hd : d ∈ C.allowed) (hs : support f ⊆ C.E) (u : Plane) :
    support (pick u d f) ⊆ C.E :=
  fun x hx => (hd.1.int_mul (-⌊areaMap u x / areaMap u d⌋) x).mpr (hs hx)

def filled (s : Finset Plane) (v : Plane → Plane) (d : Plane)
    (b : Weight) (H : Plane → Weight) : Weight :=
  fun x => b x + ∑ i ∈ s, (pick (v i) d (H i) x - H i x)

namespace Filling
variable {s : Finset Plane} {v : Plane → Plane} {b : Weight} {H : Plane → Weight}
    (F : Filling C s v d b H)
include F

theorem filled_binary (h : ∀ i ∈ s, Follows d b (H i)) (x : Plane) :
    Bit (filled s v d b H x) :=
  F.bit_sample h x (fun i => -⌊areaMap (v i) x / areaMap (v i) d⌋)

theorem filled_sites : support (filled s v d b H) ⊆ C.E := by
  intro x hx
  by_contra hn
  have h0 (f : Weight) (hs : support f ⊆ C.E) : f x = 0 :=
    notMem_support.mp fun h => hn (hs h)
  apply hx
  rw [filled,h0 b F.sites,zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  rw [h0 _ (pick_supported F.permit (F.grid i hi) _),h0 _ (F.grid i hi),sub_self]

theorem filled_sum (x : Plane) :
    ∑ a ∈ C.sites x, filled s v d b H a = (C.G x : ℝ) := by
  have he := F.meets x 0 C.allowed.zero_mem
  simp only [add_zero] at he
  unfold filled
  rw [Finset.sum_add_distrib,he,Finset.sum_comm]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i hi => ?_)
  rw [Finset.sum_sub_distrib,(F.rows i hi).pick_eq F.permit,sub_self]

theorem filled_period {e : Plane} (he : Shared s v e)
    (hm : ∀ i ∈ s, e ∈ lattice (v i) d) : Periodic (filled s v d b H) e := by
  intro x
  have hp (i : Plane) (hi : i ∈ s) : pick (v i) d (H i) (x+e) = pick (v i) d (H i) x :=
    period_span (pick_along (F.along i hi) d) (pick_across (F.transverse i hi) _) (hm i hi) x
  have hh := F.variation e he x
  rw [Finset.sum_sub_distrib] at hh
  simp only [filled,Finset.sum_sub_distrib]
  rw [Finset.sum_congr (s₁ := s) rfl hp]
  linarith

end Filling
end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Set Function Shift Corner
variable {C : Board} {v : Plane → Plane} {u w d : Plane} {s : Finset Plane}

theorem Board.transverse (h : C.E.Nonempty) (hv : ∀ i ∈ s, v i ∈ C.allowed)
    (hn : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0)
    (hu : u ∈ C.allowed) (hw : w ∈ C.allowed) (hd : det u w ≠ 0)
    (h0 : ∀ i ∈ s, v i ≠ 0) :
    ∃ d ∈ C.allowed, Shared s v d ∧ ∀ i ∈ s, areaMap (v i) d ≠ 0 := by
  obtain ⟨n,he⟩ := choose_transverse hd h0
  have hx := C.allowed.add_mem hu (C.allowed.zsmul_mem hw n)
  obtain ⟨m,hm,hs⟩ := Board.pairs h hv hn hx
  exact ⟨_,C.allowed.nsmul_mem hx m,hs,fun i hi => area_nsmul_ne (he i hi) hm⟩

theorem Filling.period_multiple {b : Weight} {H : Plane → Weight}
    (F : Filling C s v d b H) (h : C.E.Nonempty)
    (hn : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0) (hu : u ∈ C.allowed) :
    ∃ m : ℕ, 0 < m ∧ Periodic (filled s v d b H) (m • u) := by
  obtain ⟨a,ha,h1⟩ := Board.pairs h F.step hn hu
  have he i hi := Board.index h (F.step i hi) F.permit hu (F.transverse _ hi)
  obtain ⟨k,hk,h2⟩ := simultaneously s (fun i n => n • u ∈ lattice (v i) d) he
    (fun _ _ n k hm => by dsimp only; rw [mul_smul]; exact (spanL _ _).nsmul_mem hm k)
  refine ⟨k*a,Nat.mul_pos hk ha,F.filled_period ?_ ?_⟩
  · rw [mul_smul]
    exact h1.nsmul k
  intro i hi
  rw [mul_comm,mul_smul]
  exact (spanL _ _).nsmul_mem (h2 i hi) a

end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Set Function Shift

variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d u w : Plane}
    {b : Weight} {H : Plane → Weight} {L : AddSubgroup Plane}

theorem Filling.to_binary (F : Filling C s v d b H) (hn : C.E.Nonempty)
    (hv : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0)
    (hu : u ∈ C.allowed) (hw : w ∈ C.allowed) (hd : det u w ≠ 0) (h1 : u ∈ L) (h2 : w ∈ L) :
    ∃ A : Config, Binary A ∧ support A ⊆ C.E ∧ conv (lamp C.Ω) A = C.G ∧ FullIn L A := by
  obtain ⟨b',H',Q,hq⟩ := F.process (Finset.Subset.refl _)
  let g := filled s v d b' H'
  obtain ⟨a,ha,he⟩ := Q.period_multiple hn hv hu
  obtain ⟨c,hc,hf⟩ := Q.period_multiple hn hv hw
  have hs : support (lamp (support g)) ⊆ C.E := by rw [lamp_support]; exact Q.filled_sites
  refine ⟨_,lamp_binary _,hs,?_,_,L.nsmul_mem h1 a,_,L.nsmul_mem h2 c,
    det_nsmul hd ha hc,lamp_period_of_real he,lamp_period_of_real hf⟩
  funext x
  rw [Board.conv_sites hs]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum]
  change ∑ y ∈ C.sites x, realOf (lamp (support g)) y = _
  rw [real_bit_lamp (Q.filled_binary hq)]
  exact Q.filled_sum x

end PlanarTiling.Average.General
end

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Filter MeasureTheory Shift
variable {Ω E X : Region} {B G : Config} {L : AddSubgroup Plane}

open Classical in
theorem exact_board (ha : Admissible Ω) (hn : E.Nonempty) (hl : LocFinite E)
    (hs : support B ⊆ E) (hc : Solves Ω B G) (ht : TargetPeriods L G) :
    ∃ C : Board, C.E = E ∧ conv (lamp C.Ω) B = C.G ∧
      (∀ u ∈ L, Period E u → u ∈ C.allowed) ∧
      ∀ A, support A ⊆ E → conv (lamp C.Ω) A = C.G → Solves Ω A G := by
  classical
  obtain ⟨X,hX,hp,he⟩ := good_set hl.countable hc
  have hx : (Ω ∩ X).Nonempty := by
    by_contra hh
    apply ha.2.2.ne'
    exact measure_mono_null (fun x hy hx => hh ⟨x,hy,hx⟩) (ae_iff.mp hX)
  let g : Config := fun x => if x ∈ X then G x else 0
  let C : Board := ⟨E,Ω ∩ X,g,hl,ha.1.subset inter_subset_left,hx⟩
  refine ⟨C,rfl,?_,?_,?_⟩
  · funext x
    change conv (lamp (Ω ∩ X)) B x = g x
    rw [restrict_tile hs hp]
    unfold g
    split
    · exact he _ ‹_›
    · rfl
  · intro u hu h
    refine ⟨h,fun x => ?_⟩
    change g (x+u) = g x
    unfold g
    rw [← extend_site_period hn hp h x,ht u hu x]
  intro A hA h
  filter_upwards [hX] with x hh
  have hv : conv (lamp (Ω ∩ X)) A x = g x := congrFun h x
  unfold g at hv
  rwa [restrict_tile hA hp,if_pos hh,if_pos hh] at hv

end PlanarTiling.Average.General
end

/-! ## A rational projection preserving collinearity along integral directions -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

open Corner

def east : Plane := (1,0)
def north : Plane := (0,1)
def grid := spanL east north

theorem unit_det : det east north ≠ 0 := by norm_num [det,east,north]

theorem east_mem : east ∈ grid := lat_first _ _
theorem north_mem : north ∈ grid := lat_second _ _

theorem grid_iff {p : Plane} : p ∈ grid ↔ ∃ a b : ℤ, p = ((a:ℝ),(b:ℝ)) := by
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b,by ext <;> simp [east,north,zsmul_eq_mul]⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨a,b,by ext <;> simp [east,north,zsmul_eq_mul]⟩

theorem grid_span {u v x : Plane} (hu : u ∈ grid) (hv : v ∈ grid)
    (hx : x ∈ lattice u v) : x ∈ grid := by
  obtain ⟨a,b,rfl⟩ := hx
  exact grid.add_mem (grid.zsmul_mem hu _) (grid.zsmul_mem hv _)

theorem grid_shared {s : Finset Plane} {v : Plane → Plane} (hs : 1 < s.card)
    (hv : ∀ i ∈ s, v i ∈ grid) {x : Plane} (h : Shared s v x) : x ∈ grid := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hs
  exact grid_span (hv _ hi) (hv _ hj) (h i hi j hj hij.symm)

theorem clear_one (x : ℚ) : ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (m:ℝ) * (x:ℝ) = z := by
  refine ⟨x.den,x.den_pos,x.num,?_⟩
  have e := congrArg (fun q : ℚ => (q:ℝ)) x.num_div_den
  have h : (x.den:ℝ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  push_cast at e
  rw [mul_comm]
  exact ((div_eq_iff h).mp e).symm

structure Projection where
  R : Plane →+ Plane
  fixed : ∀ x ∈ grid, R x = x
  preserves : ∀ u ∈ grid, ∀ x y, areaMap u x = areaMap u y → areaMap u (R x) = areaMap u (R y)
  rational : ∀ x, ∃ m : ℕ, 0 < m ∧ m • R x ∈ grid

theorem projection : Nonempty Projection := by
  obtain ⟨r,hr⟩ := Rates.rational_retraction
  let f : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp r.toAddMonoidHom
  let R : Plane →+ Plane := {
    toFun := fun x => (f x.1,f x.2)
    map_zero' := by simp
    map_add' := by intros; simp }
  have fi (a : ℤ) : f a = a := by
    change (r a : ℝ) = _
    simpa using congrArg (fun z : ℚ => (z:ℝ)) (hr a)
  refine ⟨R,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,rfl⟩ := grid_iff.mp hx
    exact Prod.ext (fi _) (fi _)
  · intro u hu x y he
    obtain ⟨a,b,rfl⟩ := grid_iff.mp hu
    have eq (x : Plane) : areaMap ((a:ℝ),(b:ℝ)) (R x) = f (areaMap ((a:ℝ),(b:ℝ)) x) := by
      change (a:ℝ) * f x.2 - (b:ℝ) * f x.1 = f ((a:ℝ)*x.2 - (b:ℝ)*x.1)
      simp only [← zsmul_eq_mul,map_sub,map_zsmul]
    rw [eq,eq,he]
  intro x
  obtain ⟨a,ha,i,hi⟩ := clear_one (r x.1)
  obtain ⟨b,hb,j,hj⟩ := clear_one (r x.2)
  refine ⟨a*b,Nat.mul_pos ha hb,grid_iff.mpr ⟨(b:ℤ)*i,(a:ℤ)*j,?_⟩⟩
  change (a*b) • (((r x.1:ℝ),(r x.2:ℝ)):Plane) = _
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> simp only [nsmul_eq_mul,Nat.cast_mul,Int.cast_mul,
    Int.cast_natCast,← hi,← hj] <;> ring

variable {C : Board}

theorem Projection.uniform (P : Projection) (hg : grid ≤ C.allowed) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ C.E, m • P.R x ∈ grid := by
  classical
  let S := C.sites_local _ (domain_bdd east north)
  obtain ⟨m,hm,h⟩ := simultaneously S.toFinset (fun x k => k • P.R x ∈ grid)
    (fun x _ => P.rational x) (fun _ _ a b h => by dsimp; rw [mul_smul]; exact grid.nsmul_mem h b)
  refine ⟨m,hm,?_⟩
  intro x hx
  obtain ⟨y,hy,a,b,rfl⟩ := domain_rep unit_det (hg east_mem).1 (hg north_mem).1 hx
  rw [map_add,map_add,map_zsmul,map_zsmul,P.fixed _ east_mem,P.fixed _ north_mem,
    smul_add,smul_add]
  exact grid.add_mem (grid.add_mem (h y (S.mem_toFinset.mpr hy))
    (grid.nsmul_mem (grid.zsmul_mem east_mem _) _)) (grid.nsmul_mem (grid.zsmul_mem north_mem _) _)

end PlanarTiling.Average.General
end

/-! ## Density of dilated leading coefficients of infinite order -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

open Phase

def IsPoly (f : Phase.Seq) : Prop := ∃ k : ℕ, Phase.deriv^[k] f = 0

variable {f g : Phase.Seq}

theorem IsPoly.derive (h : IsPoly (Phase.deriv f)) : IsPoly f := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,by rw [iterate_succ_apply,hk]⟩

theorem IsPoly.up (h : IsPoly f) : IsPoly (Phase.deriv f) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by rw [← iterate_succ_apply,iterate_succ_apply',hk]; funext; simp [Phase.deriv]⟩

theorem IsPoly.add (a : IsPoly f) (b : IsPoly g) : IsPoly (fun n => f n + g n) := by
  obtain ⟨k,hk⟩ := a
  induction k generalizing f g with
  | zero =>
    change f = 0 at hk
    simpa [hk] using b
  | succ k ih =>
    have e : Phase.deriv (fun n => f n + g n) = fun n => Phase.deriv f n + Phase.deriv g n := by
      funext n; simp only [Phase.deriv]; abel
    apply IsPoly.derive
    rw [e]
    exact ih b.up hk

theorem IsPoly.times (a : IsPoly f) : IsPoly (fun n => n • f n) := by
  obtain ⟨k,hk⟩ := a
  induction k generalizing f with
  | zero =>
    change f = 0 at hk
    exact ⟨0,by funext n; simp [hk]⟩
  | succ k ih =>
    have e : Phase.deriv (fun n : ℤ => n • f n) = fun n => n • Phase.deriv f n + shift 1 f n := by
      funext n; simp only [Phase.deriv,shift,add_smul,one_zsmul,smul_sub]; abel
    apply IsPoly.derive
    rw [e]
    apply (ih hk).add
    refine ⟨k+1,?_⟩
    rw [← (shift_deriv 1).iterate_right,hk]
    rfl

theorem IsPoly.scale (a : IsPoly f) (q : ℕ) : IsPoly (fun n => q • f n) := by
  obtain ⟨k,hk⟩ := a
  refine ⟨k,?_⟩
  change Phase.deriv^[k] (scaled q f) = _
  rw [← (deriv_scale q).iterate_right,hk]
  funext n
  simp [scaled]

def stretch (q : ℕ) (n : ℤ) := 1 + q*n.natAbs^2

theorem power_poly (q k : ℕ) (a : T) :
    IsPoly (fun n => stretch q n ^ k • a) := by
  induction k with
  | zero => exact ⟨1,by funext x; simp [Phase.deriv]⟩
  | succ k ih =>
    convert ih.add (ih.times.times.scale q) using 1
    funext n
    rw [pow_succ' _ k,mul_smul]
    have e (y : T) : n.natAbs^2 • y = n • n • y := by
      rw [← natCast_zsmul,Nat.cast_pow,Int.natCast_natAbs,sq_abs,pow_two,mul_smul]
    exact (add_smul 1 (q*n.natAbs^2) _).trans (by rw [one_smul,mul_smul,e])

theorem power_dense (q k : ℕ) (hq : 0 < q) (hk : 0 < k) (a : T)
    (ha : ¬ IsOfFinAddOrder a) :
    DenseRange (fun n => stretch q n ^ k • a) := by
  obtain ⟨m,hm⟩ := power_poly q k a
  apply (cyclic_or_dense hm).resolve_left
  rintro ⟨p,hp,hper⟩
  have e := hper 0
  have hh : stretch q 0 ^ k < stretch q p ^ k := by
    apply Nat.pow_lt_pow_left _ hk.ne'
    simp only [stretch,Int.natAbs_natCast,Int.natAbs_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,add_zero]
    exact lt_add_of_pos_right _ (by positivity)
  apply ha
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,Nat.sub_pos_of_lt hh,?_⟩
  apply add_right_cancel (b := (stretch q 0 ^ k) • a)
  rw [← add_smul,Nat.sub_add_cancel hh.le,zero_add]
  simpa only [zero_add] using e

end PlanarTiling.Average.General
end

/-! ## The common lattice and the intermediate system of row equations -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

open Corner

variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d : Plane}

structure Directions (C : Board) (s : Finset Plane) (v : Plane → Plane) (d : Plane) : Prop where
  sites : C.E.Nonempty
  gridOK : grid ≤ C.allowed
  step : ∀ i ∈ s, v i ∈ grid
  transverse : ∀ i ∈ s, areaMap (v i) d ≠ 0
  shared : Shared s v d
  size : 1 < s.card
  independent : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0

namespace Directions
variable (D : Directions C s v d)
include D

theorem dg : d ∈ grid := grid_shared D.size D.step D.shared
theorem permit : d ∈ C.allowed := D.gridOK D.dg

theorem scale {m : ℕ} (hm : 0 < m) : Directions C s v (m • d) :=
  ⟨D.sites,D.gridOK,D.step,fun i hi => area_nsmul_ne (D.transverse i hi) hm,
    D.shared.nsmul m,D.size,D.independent⟩

def Good (s : Finset Plane) (v : Plane → Plane) (d z : Plane) : Prop :=
  Shared s v z ∧ ∀ i ∈ s, z ∈ lattice (v i) d

omit D in
theorem good_mul {z : Plane} (h : Good s v d z) (m : ℕ) : Good s v d (m • z) :=
  ⟨h.1.nsmul m,fun i hi => (spanL _ _).nsmul_mem (h.2 i hi) m⟩

omit D in
theorem good_lin {u w : Plane} (hu : Good s v d u) (hw : Good s v d w)
    (a b : ℤ) : Good s v d (a • u + b • w) := by
  have H {p q : Plane} (h : u ∈ lattice p q) (g : w ∈ lattice p q) :
      a • u + b • w ∈ lattice p q :=
    (spanL p q).add_mem ((spanL p q).zsmul_mem h a) ((spanL p q).zsmul_mem g b)
  exact ⟨fun i hi j hj hne => H (hu.1 i hi j hj hne) (hw.1 i hi j hj hne),
    fun i hi => H (hu.2 i hi) (hw.2 i hi)⟩

theorem enlarge {z : Plane} (hz : z ∈ grid) :
    ∃ n : ℕ, 0 < n ∧ Good s v d (n • z) := by
  have h := D.gridOK hz
  have ha (i) (hi : i ∈ s) := D.gridOK (D.step i hi)
  obtain ⟨p,hp,he⟩ := Board.pairs D.sites ha D.independent h
  obtain ⟨q,hq,hf⟩ := simultaneously s (fun i m => m • z ∈ lattice (v i) d)
    (fun i hi => Board.index D.sites (ha i hi) D.permit h (D.transverse i hi))
    (fun _ _ m k hh => by dsimp; rw [mul_smul]; exact (spanL _ _).nsmul_mem hh k)
  refine ⟨p*q,Nat.mul_pos hp hq,?_,?_⟩
  · rw [mul_comm,mul_smul]
    exact he.nsmul q
  intro i hi
  rw [mul_smul]
  exact (spanL _ _).nsmul_mem (hf i hi) p

theorem universal (P : Projection) :
    ∃ q : ℕ, 0 < q ∧ ∀ x ∈ C.E, Good s v d (q • P.R x) := by
  obtain ⟨m,hm,he⟩ := P.uniform D.gridOK
  obtain ⟨a,ha,ha'⟩ := D.enlarge east_mem
  obtain ⟨b,hb,hb'⟩ := D.enlarge north_mem
  refine ⟨a*b*m,by positivity,?_⟩
  intro x hx
  obtain ⟨i,j,h⟩ := he x hx
  rw [mul_smul,h,smul_add,smul_comm (a*b) i,smul_comm (a*b) j]
  apply good_lin
  · rw [mul_comm,mul_smul]
    exact good_mul ha' b
  rw [mul_smul]
  exact good_mul hb' a

end Directions

structure Draft (C : Board) (s : Finset Plane) (v : Plane → Plane)
    (d : Plane) (b : Weight) (H : Plane → Weight) : Prop where
  dir : Directions C s v d
  binary : ∀ x, Bit (b x)
  sites : support b ⊆ C.E
  meets : C.Meets b
  band : ∀ i, ∀ x, H i x ∈ Icc (0:ℝ) 1
  grid : ∀ i ∈ s, support (H i) ⊆ C.E
  along : ∀ i ∈ s, Periodic (H i) (v i)
  rows : ∀ i ∈ s, C.RowStable (v i) d (H i)
  variation : ∀ e, Shared s v e → ∀ x,
    b (x+e) - b x = ∑ i ∈ s, (H i (x+e) - H i x)

end PlanarTiling.Average.General
end

/-! ## Resampling along rows preserves all incidence sums -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

open Corner
open scoped Classical

variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d : Plane}
    {b : Weight} {H : Plane → Weight} {P : Projection} {q : ℕ}

structure Scheme (C : Board) (s : Finset Plane) (v : Plane → Plane) (d : Plane)
    (P : Projection) (q : ℕ) : Prop where
  dir : Directions C s v d
  positive : 0 < q
  good : ∀ x ∈ C.E, Directions.Good s v d (q • P.R x)

def offset (P : Projection) (q m : ℕ) (x : Plane) := m • q • P.R x

def pull (C : Board) (P : Projection) (q m : ℕ) (f : Weight) : Weight :=
  fun x => if x ∈ C.E then f (x + offset P q m x) else 0

theorem pull_support (m : ℕ) (f : Weight) : support (pull C P q m f) ⊆ C.E := by
  intro x hx
  by_contra h
  exact hx (by simp [pull,h])

theorem offset_add (m : ℕ) (x e : Plane) (he : e ∈ grid) :
    x + e + offset P q m (x+e) = x + offset P q m x + (1+q*m) • e := by
  simp only [offset,map_add,smul_add,P.fixed _ he,add_smul,one_smul]
  rw [← mul_smul m q e,mul_comm m]
  abel

theorem offset_area (m : ℕ) {a b u : Plane} (hu : u ∈ grid)
    (he : areaMap u a = areaMap u b) :
    areaMap u (offset P q m a) = areaMap u (offset P q m b) := by
  simp only [offset,map_nsmul,P.preserves _ hu _ _ he]

theorem row_periodic {u : Plane} {f : Weight} (hp : Periodic f u)
    (hd : areaMap u d ≠ 0) {a b : Plane} (ha : a ∈ lattice u d)
    (hb : b ∈ lattice u d) (he : areaMap u a = areaMap u b) (x : Plane) :
    f (x+a) = f (x+b) := by
  obtain ⟨i,j,rfl⟩ := ha
  obtain ⟨k,l,rfl⟩ := hb
  simp only [map_add,map_zsmul,area_self,smul_zero,zero_add] at he
  simp only [zsmul_eq_mul] at he
  obtain rfl := Int.cast_injective (α := ℝ) (mul_right_cancel₀ hd he)
  rw [add_comm (i • u),add_comm (k • u),← add_assoc,← add_assoc,
    (hp.zsmul i) _, (hp.zsmul k) _]

namespace Scheme
variable (W : Scheme C s v d P q) (F : Draft C s v d b H)
include W

theorem good_offset (m : ℕ) {x : Plane} (hx : x ∈ C.E) :
    Directions.Good s v d (offset P q m x) := Directions.good_mul (W.good x hx) m

include F
theorem row_eq (m : ℕ) {i : Plane} (hi : i ∈ s)
    (x : Plane) (t : ℝ) {z : Plane} (hz : z ∈ C.allowed) :
    ∑ a ∈ C.row x (v i) t, pull C P q m (H i) (a+z) =
    ∑ a ∈ C.row x (v i) t, H i (a+z) := by
  by_cases hn : (C.row x (v i) t).Nonempty
  · obtain ⟨a,ha⟩ := hn
    have loc (y) (hy : y ∈ C.row x (v i) t) : y+z ∈ C.E :=
      (hz.1 y).mp (Board.site_iff.mp (Board.row_iff.mp hy).1).1
    have same (y) (hy : y ∈ C.row x (v i) t) :
        areaMap (v i) (y+z) = areaMap (v i) (a+z) := by
      rw [map_add,map_add,(Board.row_iff.mp hy).2,(Board.row_iff.mp ha).2]
    have h := (W.good_offset m (loc a ha)).2 i hi
    obtain ⟨p,n,he⟩ := (W.good_offset m (loc a ha)).2 i hi
    refine Eq.trans ?_ ((F.rows i hi).period W.dir.permit x t hz n)
    apply Finset.sum_congr rfl
    intro y hy
    rw [pull,if_pos (loc y hy),row_periodic (F.along i hi) (W.dir.transverse _ hi)
      ((W.good_offset m (loc y hy)).2 i hi) h (offset_area m (W.dir.step _ hi) (same y hy)),
      he,add_comm (p • v i),← add_assoc,(F.along _ hi).zsmul p _]
  rw [Finset.not_nonempty_iff_eq_empty.mp hn]
  simp

theorem sum_eq (m : ℕ) {i : Plane} (hi : i ∈ s)
    (x : Plane) {z : Plane} (hz : z ∈ C.allowed) :
    ∑ a ∈ C.sites x, pull C P q m (H i) (a+z) =
    ∑ a ∈ C.sites x, H i (a+z) := by
  have hh (a : Plane) (ha : a ∈ C.sites x) :
      areaMap (v i) a ∈ (C.sites x).image (areaMap (v i)) :=
    Finset.mem_image_of_mem _ ha
  rw [← Finset.sum_fiberwise_of_maps_to hh,← Finset.sum_fiberwise_of_maps_to hh
    (fun a => H i (a+z))]
  exact Finset.sum_congr rfl (fun t _ => W.row_eq F m hi x t hz)

theorem meets (m : ℕ) : C.Meets (pull C P q m b) := by
  intro x z hz
  refine Eq.trans ?_ (F.meets x z hz)
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  have eq (a : Plane) (ha : a ∈ C.sites x) :
      pull C P q m b (a+z) - b (a+z) =
      ∑ i ∈ s, (pull C P q m (H i) (a+z) - H i (a+z)) := by
    have h : a+z ∈ C.E := (hz.1 a).mp (Board.site_iff.mp ha).1
    simpa only [pull,if_pos h] using F.variation _ (W.good_offset m h).1 (a+z)
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi => by rw [Finset.sum_sub_distrib,W.sum_eq F m hi x hz,sub_self]

end Scheme

end PlanarTiling.Average.General
end

/-! ## Dilation acts by powers on constant higher differences -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

open scoped Classical
variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d : Plane}
    {b : Weight} {H : Plane → Weight} {P : Projection} {q : ℕ}


def sampled (C : Board) (P : Projection) (q m : ℕ) (H : Plane → Weight) :=
  fun i => pull C P q m (H i)

def high (d : Plane) (H : Plane → Weight) (k : ℕ) (i x : Plane) :=
  Phase.deriv^[k] (phase (trace (H i) x d))

def degree (C : Board) (s : Finset Plane) (d : Plane) (H : Plane → Weight) (k : ℕ) : Prop :=
  ∀ i ∈ s, ∀ x ∈ C.E, high d H k i x = 0

namespace Scheme
variable (W : Scheme C s v d P q) (F : Draft C s v d b H)
include W F

theorem repull (m : ℕ) : Draft C s v d (pull C P q m b) (sampled C P q m H) := by
  refine ⟨W.dir,?_,pull_support _ _,W.meets F m,?_,fun i _ => pull_support _ _,?_,?_,?_⟩
  · intro x
    rw [pull]
    split
    · exact F.binary _
    exact Or.inl rfl
  · intro i x
    rw [sampled,pull]
    split
    · exact F.band _ _
    simp
  · intro i hi x
    have he := W.dir.step _ hi
    simp only [sampled,pull,← (W.dir.gridOK he).1 x,offset_add m _ _ he,
      (F.along i hi).nsmul (1+q*m) _]
  · intro i hi x t z hz
    simp only [sampled,add_assoc]
    rw [W.row_eq F m hi x t (C.allowed.add_mem hz W.dir.permit),W.row_eq F m hi x t hz]
    simpa only [add_assoc] using F.rows i hi x t z hz
  intro e he x
  have hg := grid_shared W.dir.size W.dir.step he
  simp only [sampled,pull,← (W.dir.gridOK hg).1 x,offset_add m _ _ hg]
  by_cases hx : x ∈ C.E
  · simpa only [if_pos hx] using F.variation _ (he.nsmul (1+q*m)) (x+offset P q m x)
  simp [hx]

theorem phase_sample (m : ℕ) {i x : Plane} (hi : i ∈ s) (hx : x ∈ C.E) :
    ∃ j : ℤ, phase (trace (sampled C P q m H i) x d) =
        Phase.sample (1+q*m) (Phase.shift j (phase (trace (H i) x d))) := by
  obtain ⟨a,j,h⟩ := (W.good_offset m hx).2 i hi
  refine ⟨j,?_⟩
  funext n
  have ht := grid.zsmul_mem W.dir.dg n
  have hy := ((W.dir.gridOK ht).1 x).mp hx
  simp only [phase,trace,sampled,pull,if_pos hy,offset_add m _ _ ht,h,Phase.sample,Phase.shift]
  have e : x + (a • v i + j • d) + (1+q*m) • n • d =
      x + ((↑(1+q*m : ℕ):ℤ)*n + j) • d + a • v i := by
    rw [add_smul _ j,mul_smul _ n,natCast_zsmul]
    abel
  rw [e,(F.along i hi).zsmul _ _]

theorem high_eq (m k : ℕ) {i x : Plane} (hi : i ∈ s) (hx : x ∈ C.E)
    {a : Phase.T} (ha : high d H k i x = fun _ => a) :
    high d (sampled C P q m H) k i x = fun _ => ((1+q*m)^k) • a := by
  obtain ⟨j,hj⟩ := W.phase_sample F m hi hx
  unfold high
  rw [hj]
  apply Phase.sample_top
  rw [← (Phase.shift_deriv j).iterate_right]
  exact congrArg (Phase.shift j) ha

end Scheme

end PlanarTiling.Average.General
end

/-! ## Pointwise limits retain the equations and converge on phase derivatives -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d : Plane}
    {b : Weight} {H : Plane → Weight} {P : Projection} {q : ℕ}


variable {l : Ultrafilter ℤ} {f g : ℤ → ℝ} {a c : ℝ}

theorem lim_equal {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : X} {f g : ℤ → X} (hf : Tendsto f (l : Filter ℤ) (𝓝 a))
    (hg : Tendsto g (l : Filter ℤ) (𝓝 b)) (h : ∀ n, f n = g n) : a = b :=
  tendsto_nhds_unique hf (hg.congr (fun n => (h n).symm))

theorem lim_site {u : ℤ → Weight} {f : Weight}
    (h : ∀ n, support (u n) ⊆ C.E) (ht : ∀ x, Tendsto (fun n => u n x) (l : Filter ℤ) (𝓝 (f x))) :
    support f ⊆ C.E := by
  intro x hx
  by_contra hn
  apply hx
  apply lim_equal (ht x) tendsto_const_nhds
  exact fun n => notMem_support.mp fun he => hn (h n he)

theorem limit_draft {u : ℤ → Weight} {V : ℤ → Plane → Weight}
    (h : ∀ n, Draft C s v d (u n) (V n)) (l : Ultrafilter ℤ) :
    ∃ b H, Draft C s v d b H ∧
      ∀ (i x : Plane) (k : ℕ), Tendsto (fun n => high d (V n) k i x)
        (l : Filter ℤ) (𝓝 (high d H k i x)) := by
  have hu (x : Plane) := compact_limit (isCompact_Icc (a := (0:ℝ)) (b := 1)) l
    (fun n => u n x) (Eventually.of_forall fun n => ((h n).binary x).unit)
  have hv (i x : Plane) := compact_limit (isCompact_Icc (a := (0:ℝ)) (b := 1)) l
    (fun n => V n i x) (Eventually.of_forall fun n => (h n).band i x)
  choose b _ hb using hu
  choose H hH ht using hv
  refine ⟨b,H,⟨(h 0).dir,?_,lim_site (fun n => (h n).sites) hb,?_,hH,
    fun i hi => lim_site (fun n => (h n).grid i hi) (ht i),?_,?_,?_⟩,?_⟩
  · intro x
    have hm : IsClosed ({0,1} : Set ℝ) := (by simp : ({0,1} : Set ℝ).Finite).isClosed
    exact hm.mem_of_tendsto (hb x) (Eventually.of_forall fun n => (h n).binary x)
  · intro x z hz
    exact lim_equal (tendsto_finset_sum _ (fun a _ => hb (a+z))) tendsto_const_nhds
      (fun n => (h n).meets x z hz)
  · intro i hi x
    exact lim_equal (ht i (x+v i)) (ht i x) (fun n => (h n).along i hi x)
  · intro i hi x t z hz
    exact lim_equal (tendsto_finset_sum _ (fun a _ => ht i (a+z+d)))
      (tendsto_finset_sum _ (fun a _ => ht i (a+z))) (fun n => (h n).rows i hi x t z hz)
  · intro e he x
    exact lim_equal ((hb (x+e)).sub (hb x))
      (tendsto_finset_sum _ (fun i _ => (ht i (x+e)).sub (ht i x)))
      (fun n => (h n).variation e he x)
  intro i x k
  apply ((Phase.deriv_cont.iterate k).tendsto _).comp
  apply tendsto_pi_nhds.mpr
  exact fun j => (Phase.continuous_frac.tendsto _).comp (ht i (x+j • d))

theorem near_zero {U : ℤ → Phase.T} (h : DenseRange U) :
    ∃ l : Ultrafilter ℤ, Tendsto U (l : Filter ℤ) (𝓝 0) := by
  let l := comap U (𝓝 0)
  haveI : l.NeBot := by
    apply comap_neBot_iff.mpr
    intro S hS
    obtain ⟨V,hvs,hv,hz⟩ := mem_nhds_iff.mp hS
    obtain ⟨_,hy,n,rfl⟩ := mem_closure_iff.mp (h 0) V hv hz
    exact ⟨n,hvs hy⟩
  exact ⟨Ultrafilter.of l,tendsto_iff_comap.mpr (Ultrafilter.of_le l)⟩

end PlanarTiling.Average.General
end

/-! ## Eliminating one coefficient while preserving previously bounded orders -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d : Plane}
    {b : Weight} {H : Plane → Weight} {P : Projection} {q : ℕ}


def quiet (d : Plane) (H : Plane → Weight) (k : ℕ) (i x : Plane) : Prop :=
  IsOfFinAddOrder (high d H k i x 0)

theorem degree_top {k : ℕ} (hd : degree C s d H (k+1)) {i x : Plane}
    (hi : i ∈ s) (hx : x ∈ C.E) :
    high d H k i x = fun _ => high d H k i x 0 :=
  Phase.deriv_zero (show Phase.deriv (high d H k i x) = 0 by
    rw [high,← iterate_succ_apply' Phase.deriv]; exact hd i hi x hx)

namespace Draft
variable (F : Draft C s v d b H)
include F

theorem improve {k : ℕ} (hk : 0 < k) (hd : degree C s d H (k+1))
    {i x : Plane} (hi : i ∈ s) (hx : x ∈ C.E) :
    ∃ c K, Draft C s v d c K ∧ degree C s d K (k+1) ∧ quiet d K k i x ∧
      ∀ j ∈ s, ∀ y ∈ C.E, quiet d H k j y → quiet d K k j y := by
  by_cases he : quiet d H k i x
  · exact ⟨b,H,F,hd,he,fun _ _ _ _ e => e⟩
  obtain ⟨P⟩ := projection
  obtain ⟨q,hq,hg⟩ := F.dir.universal P
  let W : Scheme C s v d P q := ⟨F.dir,hq,hg⟩
  let V := fun n : ℤ => sampled C P q (n.natAbs^2) H
  obtain ⟨l,hl⟩ := near_zero (power_dense q k hq hk _ he)
  obtain ⟨c,K,hK,ht⟩ := limit_draft (V := V) (fun n => W.repull F (n.natAbs^2)) l
  have eq {j y : Plane} (hj : j ∈ s) (hy : y ∈ C.E) (n : ℤ) :
      high d (V n) k j y = fun _ => stretch q n ^ k • high d H k j y 0 :=
    W.high_eq F _ k hj hy (degree_top hd hj hy)
  refine ⟨c,K,hK,?_,?_,?_⟩
  · intro j hj y hy
    refine lim_equal (ht j y (k+1)) tendsto_const_nhds (fun n => ?_)
    exact W.high_eq F _ (k+1) hj hy (a := 0) (hd j hj y hy) |>.trans (by funext; simp)
  · have h0 : high d K k i x 0 = 0 := lim_equal (tendsto_pi_nhds.mp (ht i x k) 0)
      hl (fun n => congrFun (eq hi hx n) 0)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,one_pos,by rw [one_smul,h0]⟩
  intro j hj y hy hy'
  obtain ⟨p,hp,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy'
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p,hp,?_⟩
  refine lim_equal ((tendsto_pi_nhds.mp (ht j y k) 0).const_smul p)
    tendsto_const_nhds (fun n => ?_)
  rw [eq hj hy n,smul_comm p,hz,smul_zero]

theorem many {k : ℕ} (hk : 0 < k) (hd : degree C s d H (k+1))
    (R : Finset (Plane × Plane)) (hr : ∀ a ∈ R, a.1 ∈ s ∧ a.2 ∈ C.E) :
    ∃ c K, Draft C s v d c K ∧ degree C s d K (k+1) ∧ ∀ a ∈ R, quiet d K k a.1 a.2 := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨b,H,F,hd,by simp⟩
  | @insert a R _ ih =>
    have hh (x) (h : x ∈ R) := hr x (Finset.mem_insert_of_mem h)
    obtain ⟨c,K,hK,hd',ht⟩ := ih hh
    obtain ⟨hi,hx⟩ := hr a (Finset.mem_insert_self _ _)
    obtain ⟨c',K',hf,he,hq,hp⟩ := hK.improve hk hd' hi hx
    refine ⟨c',K',hf,he,?_⟩
    intro p hp'
    rcases Finset.mem_insert.mp hp' with rfl|h
    · exact hq
    exact hp _ (hh _ h).1 _ (hh _ h).2 (ht _ h)

end Draft

end PlanarTiling.Average.General
end

/-! ## Clearing denominators on finite representatives and descending in degree -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d : Plane}
    {b : Weight} {H : Plane → Weight} {P : Projection} {q : ℕ}


namespace Draft
variable (F : Draft C s v d b H)
include F

theorem uniform {k : ℕ} (hk : 0 < k) (hd : degree C s d H (k+1)) :
    ∃ c K, Draft C s v d c K ∧ degree C s d K (k+1) ∧
      ∃ p : ℕ, 0 < p ∧ ∀ i ∈ s, ∀ x ∈ C.E, p • high d K k i x 0 = 0 := by
  classical
  let A (i : Plane) := C.sites_local _ (domain_bdd (v i) d)
  let R := s.biUnion (fun i => (A i).toFinset.image (fun x => (i,x)))
  have hr : ∀ a ∈ R, a.1 ∈ s ∧ a.2 ∈ C.E := by
    intro a ha
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hi,((A i).mem_toFinset.mp hx).1⟩
  obtain ⟨c,K,hK,he,hq⟩ := F.many hk hd R hr
  obtain ⟨p,hp,h⟩ := simultaneously R
    (fun a n => n • high d K k a.1 a.2 0 = 0)
    (fun a ha => isOfFinAddOrder_iff_nsmul_eq_zero.mp (hq a ha))
    (fun _ _ m n hg => by dsimp only at *; rw [mul_smul,hg,smul_zero])
  refine ⟨c,K,hK,he,p,hp,?_⟩
  intro i hi x hx
  obtain ⟨y,hy,a,j,rfl⟩ := domain_rep (F.dir.transverse i hi)
    (F.dir.gridOK (F.dir.step i hi)).1 F.dir.permit.1 hx
  have hm : (i,y) ∈ R := Finset.mem_biUnion.mpr
    ⟨i,hi,Finset.mem_image.mpr ⟨y,(A i).mem_toFinset.mpr hy,rfl⟩⟩
  have et : phase (trace (K i) (y+a • v i+j • d) d) =
      Phase.shift j (phase (trace (K i) y d)) := by
    funext n
    simp only [phase,trace,Phase.shift,add_smul]
    rw [show y+a • v i+j • d+n • d = y+(n • d+j • d)+a • v i by abel,
      (hK.along i hi).zsmul _ _]
  have hh : high d K k i (y+a • v i+j • d) = fun _ => high d K k i y 0 := by
    rw [high,et,← (Phase.shift_deriv j).iterate_right]
    exact congrArg (Phase.shift j) (degree_top he hi hy.1)
  rw [hh]
  exact h _ hm

theorem slower {p : ℕ} (hp : 0 < p) :
    Draft C s v (p • d) b H :=
  ⟨F.dir.scale hp,F.binary,F.sites,F.meets,F.band,F.grid,F.along,
    fun _ hi => (F.rows _ hi).nsmul F.dir.permit p,F.variation⟩

theorem lower {k : ℕ} (hk : 0 < k) (hd : degree C s d H (k+1)) :
    ∃ e c K, Draft C s v e c K ∧ degree C s e K k := by
  obtain ⟨c,K,hK,he,p,hp,h⟩ := F.uniform hk hd
  refine ⟨p • d,c,K,hK.slower hp,?_⟩
  intro i hi x hx
  have et : phase (trace (K i) x (p • d)) = Phase.sample p (phase (trace (K i) x d)) := by
    funext n
    simp only [phase,trace,Phase.sample,mul_comm (p:ℤ) n,mul_smul,natCast_zsmul]
  obtain ⟨m,hm⟩ := dvd_pow_self p hk.ne'
  have hz : p^k • high d K k i x 0 = 0 := by
    rw [hm,mul_comm,mul_smul,h i hi x hx,smul_zero]
  rw [high,et,Phase.sample_top (degree_top he hi hx) p,hz]
  rfl

theorem finish (hd : degree C s d H 1) : Filling C s v d b H := by
  refine ⟨F.binary,F.sites,F.meets,fun i hi => F.dir.gridOK (F.dir.step i hi),
    F.dir.transverse,F.dir.permit,F.dir.shared,fun i _ => F.band i,F.grid,F.along,?_,
    F.rows,F.variation⟩
  intro i hi x
  by_cases hx : x ∈ C.E
  · have h := congrFun (hd i hi x hx) 0
    simp only [high,iterate_one,Phase.deriv,phase,trace,zero_add,one_zsmul,
      zero_smul,add_zero,Pi.zero_apply,sub_eq_zero] at h
    exact h
  have h₁ : H i x = 0 := notMem_support.mp (fun e => hx (F.grid i hi e))
  have h₂ : H i (x+d) = 0 :=
    notMem_support.mp (fun e => hx ((F.dir.permit.1 x).mpr (F.grid i hi e)))
  simp only [h₁,h₂]

theorem solve (k : ℕ) (hd : degree C s d H (k+1)) :
    ∃ e c K, Filling C s v e c K := by
  induction k generalizing b H d with
  | zero => exact ⟨d,b,H,F.finish hd⟩
  | succ k ih =>
    obtain ⟨e,c,K,hK,he⟩ := F.lower (Nat.succ_pos k) hd
    exact ih hK he

end Draft

end PlanarTiling.Average.General
end

/-! ## The general fixed-region theorem, including an almost everywhere periodic target -/

noncomputable section
namespace PlanarTiling.Average.General
open Function Set Shift Filter Topology

open MeasureTheory
variable {C : Board} {s : Finset Plane} {v : Plane → Plane} {d : Plane}
    {b : Weight} {H : Plane → Weight} {P : Projection} {q : ℕ}


theorem Pattern.finish (P : Pattern C) (hn : C.E.Nonempty) (hg : grid ≤ C.allowed)
    (hs : 1 < P.s.card) (hv : ∀ i ∈ P.s, P.v i ∈ grid) :
    ∃ A : Config, Binary A ∧ support A ⊆ C.E ∧ conv (lamp C.Ω) A = C.G ∧ FullIn grid A := by
  have hd : Directions C P.s P.v P.d :=
    ⟨hn,hg,hv,P.transversal,P.shared,hs,P.independent⟩
  obtain ⟨m,hm,he⟩ := simultaneously P.s
    (fun i a => C.RowStable (P.v i) (a • P.d) (P.h i))
    (fun _ hi => P.row_period hi)
    (fun _ _ n k h => by
      dsimp only
      rw [mul_smul]
      exact Board.RowStable.nsmul h (C.allowed.nsmul_mem P.permitted _) _)
  have F : Draft C P.s P.v (m • P.d) (realOf P.B) P.h := by
    refine ⟨hd.scale hm,?_,?_,Board.meets_of_eq P.sites P.exact_cover,P.h_range,
      fun _ hi => P.h_support hi,fun i _ => P.h_period i,he,
      fun _ hh => project_variation P.bdd (product_integer_zero P.kill) hh⟩
    · intro x
      rcases P.binary x with h|h <;> simp only [Bit,realOf,h] <;> norm_num
    intro x hx
    exact P.sites (fun h => hx (by simp only [realOf,h,Int.cast_zero]))
  have hdeg : degree C P.s (m • P.d) P.h (P.s.card-2+1) := by
    intro i hi x _
    have hh : phase (trace (P.h i) x (m • P.d)) =
        Phase.sample m (phase (trace (P.h i) x P.d)) := by
      funext n
      simp only [phase,trace,Phase.sample,mul_comm (m:ℤ) n,mul_smul,natCast_zsmul]
    rw [high,hh,show P.s.card-2+1 = (P.s.erase i).card by
      rw [Finset.card_erase_of_mem hi]; omega]
    exact Phase.sample_kill (P.polynomial hi x) m
  obtain ⟨e,c,K,hK⟩ := F.solve _ hdeg
  exact hK.to_binary hn P.independent (hg east_mem) (hg north_mem) unit_det east_mem north_mem

theorem Board.periodize {B : Config} (hn : C.E.Nonempty) (hg : grid ≤ C.allowed)
    (hb : Binary B) (hs : support B ⊆ C.E) (he : conv (lamp C.Ω) B = C.G)
    (hz : Shift.piece B s v = 0) (ha : ∀ i ∈ s, v i ∈ grid)
    (hnz : ∀ i ∈ s, v i ≠ 0) (hsize : 1 < s.card)
    (hv : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0) :
    ∃ A : Config, Binary A ∧ support A ⊆ C.E ∧ conv (lamp C.Ω) A = C.G ∧ FullIn grid A := by
  have hh i hi := hg (ha i hi)
  obtain ⟨r,hr,hsh,ht⟩ := Board.transverse hn hh hv (hg east_mem) (hg north_mem) unit_det hnz
  let P : Pattern C := ⟨B,s,v,r,hb,hs,he,hz,hh,hr,hsh,ht,hv⟩
  exact P.finish hn hg hsize ha

theorem target_rep {G : Config} (ht : ∀ a ∈ grid, ∀ᵐ x ∂volume, G (x+a) = G x) :
    ∃ V : Config, TargetPeriods grid V ∧ V =ᶠ[ae volume] G := by
  classical
  let good := fun x : Plane => ∀ a ∈ grid, G (x+a) = G x
  let V : Config := fun x => if good x then G x else 0
  have eq {x : Plane} (h : good x) {a : Plane} (ha : a ∈ grid) : good (x+a) := by
    intro b hb
    rw [add_assoc,h _ (grid.add_mem ha hb),h _ ha]
  refine ⟨V,?_,?_⟩
  · intro a ha x
    have e : good (x+a) ↔ good x := ⟨fun h => by
      simpa only [add_neg_cancel_right] using eq h (grid.neg_mem ha),fun h => eq h ha⟩
    simp only [V,e]
    split
    · exact ‹good x› a ha
    rfl
  have count : (grid : Set Plane).Countable := by
    apply (countable_range (fun z : ℤ × ℤ => ((z.1:ℝ),(z.2:ℝ)))).mono
    intro x hx
    obtain ⟨a,b,rfl⟩ := grid_iff.mp hx
    exact ⟨(a,b),rfl⟩
  letI := count.to_subtype
  have hm : ∀ᵐ x ∂volume, ∀ a : ↥grid, G (x+a.val) = G x :=
    ae_all_iff.mpr (fun a => ht _ a.property)
  filter_upwards [hm] with x hx
  exact if_pos (show good x from fun a ha => hx ⟨a,ha⟩)

/-- Lemma 7.1. The same allowed sites and the same a.e. coverage are retained. -/
theorem fixedRegion {E Γ : Region} {G B : Config}
    (ha : Admissible E) (hl : LocFinite Γ) (hΓ : ∀ a ∈ grid, Period Γ a)
    (hb : Binary B) (hs : support B ⊆ Γ) (hc : Solves E B G)
    (ht : ∀ a ∈ grid, ∀ᵐ x ∂volume, G (x+a) = G x)
    (hz : Shift.piece B s v = 0) (hv : ∀ i ∈ s, v i ∈ grid)
    (hnz : ∀ i ∈ s, v i ≠ 0) (hsize : 1 < s.card)
    (hi : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → det (v i) (v j) ≠ 0) :
    ∃ g : Config, Binary g ∧ support g ⊆ Γ ∧ Solves E g G ∧ FullIn grid g := by
  by_cases hn : Γ.Nonempty
  · obtain ⟨V,hV,heq⟩ := target_rep ht
    have hV' : Solves E B V := by
      filter_upwards [hc,heq] with x hx hy
      exact hx.trans hy.symm
    obtain ⟨C,hC,he,hper,hback⟩ := exact_board ha hn hl hs hV' hV
    have allowed : grid ≤ C.allowed := fun a h => hper a h (hΓ a h)
    obtain ⟨g,hg',hsub,hsol,hfull⟩ := Board.periodize (C := C) (by rwa [hC]) allowed
      hb (by rwa [hC]) he hz hv hnz hsize hi
    rw [hC] at hsub
    refine ⟨g,hg',hsub,?_,hfull⟩
    filter_upwards [hback g hsub hsol,heq] with x hx hy
    exact hx.trans hy
  have zero (x : Plane) : B x = 0 := by
    by_contra h
    exact hn ⟨x,hs h⟩
  exact ⟨B,hb,hs,hc,east,east_mem,north,north_mem,unit_det,
    fun x => (zero _).trans (zero x).symm, fun x => (zero _).trans (zero x).symm⟩

end PlanarTiling.Average.General
end
