import PlanarTiling.LiftTableHorizontal
import PlanarTiling.Coverage

/-! The real-plane construction of Section 2, conditional only on the
finite two-table assertion. All interval endpoints are included in the
pointwise proof with the manuscript's half-open convention. -/
noncomputable section
namespace PlanarTiling.LiftTable
open Set CompactMasks

open Table

def Active (E : ℤ → ℤ → ℤ → Prop) (e : Bool) (h q : ℤ) : Prop :=
  if e then E h q (q-h) else h%(k:ℤ) = 0 ∧ q%2 = 0

def offset (e : Bool) (h : ℤ) : ℝ := if e then slope*h else 0
def center (e : Bool) (h q : ℤ) : Plane := (h,offset e h + (q:ℝ)/D)

def centers (E : ℤ → ℤ → ℤ → Prop) : Region :=
  {x | ∃ e h q, Active E e h q ∧ center e h q = x}

variable {E : ℤ → ℤ → ℤ → Prop}

theorem centers_countable (E : ℤ → ℤ → ℤ → Prop) : (centers E).Countable := by
  apply (countable_range (fun p : Bool × ℤ × ℤ => center p.1 p.2.1 p.2.2)).mono
  rintro x ⟨e,h,q,_,rfl⟩
  exact ⟨(e,h,q),rfl⟩

theorem align (m : ℤ) (n : ℕ) (y : ℝ) :
    phase (y - offset true (m-n)) (shearBase n) =
      phase y ((m:ℝ) - ((n%4:ℕ):ℝ)*k) := by
  unfold phase
  congr 2
  simp only [offset,if_true,shearBase,Int.cast_sub,Int.cast_natCast]
  ring

theorem active_iff (he : Good E) (t e : Bool) (m q : ℤ) (y : ℝ) (n : ℕ)
    (hn : n ∈ indices t)
    (hy : y - offset e (m-n) - (q:ℝ)/D ∈ vertical t n) :
    Active E e (m-n) q ↔ Route E t m y e n := by
  obtain ⟨hp,hz⟩ := vertical_residues hn hy
  cases e
  · simp only [offset,Bool.false_eq_true,if_false,sub_zero,Int.ModEq] at hp
    simp only [Route,Active,First,Bool.false_eq_true,if_false,hn,true_and,Int.ModEq]
    unfold k
    omega
  rw [align] at hz
  simp only [Route,Active,Second,Select,hn,true_and,if_true]
  cases t
  · simp only [Bool.false_eq_true,if_false,row,tag,sub_zero] at hz ⊢
    exact he.entry_congr rfl hz (hz.sub_right _)
  · simp only [if_true,row,tag] at hz ⊢
    rw [show phase y ((m:ℝ) - ((n%4:ℕ):ℝ)*k) - m + (m-n) =
         phase y ((m:ℝ) - ((n%4:ℕ):ℝ)*k) - n by ring]
    have hf := hz.sub_right (m-n)
    rw [show phase y ((m:ℝ) - ((n%4:ℕ):ℝ)*k) - n - (m-n) =
         phase y ((m:ℝ) - ((n%4:ℕ):ℝ)*k) - m by ring] at hf
    exact he.entry_congr rfl hz hf

theorem mem_tile (x : Plane) :
    x ∈ paperTile ↔ ∃ t n, n ∈ indices t ∧ x ∈ CompactMasks.slab t n := by
  simp only [paperTile,CompactMasks.stripFamily,mem_union,mem_iUnion,List.mem_toFinset,
    Bool.exists_bool,exists_prop]

theorem hit (x : Plane) (h q : ℤ) (e t : Bool) (n : ℕ) :
    x - center e h q ∈ CompactMasks.slab t n ↔
      (x.1 - ((h+n:ℤ):ℝ) ∈ cut t ∧ x.2 - offset e h - (q:ℝ)/D ∈ vertical t n) := by
  simp only [center,CompactMasks.slab,mem_prod,Prod.fst_sub,Prod.snd_sub,sub_add_eq_sub_sub]
  apply and_congr_left
  intro _
  cases t <;> simp [leftX,rightX,cut] <;>
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem pointwise (he : Good E) (x : Plane) :
    ∃! a : Plane, a ∈ centers E ∧ x-a ∈ paperTile := by
  obtain ⟨⟨t,m⟩,hx,hx'⟩ := Construction.horiz_coords x.1
  obtain ⟨⟨e,n⟩,hr,hr'⟩ := horizontal he t m x.2
  have hn : n ∈ indices t := route_index hr
  obtain ⟨q,hq,hq'⟩ := unique_vertical t n (x.2-offset e (m-n))
  refine ⟨center e (m-n) q, ⟨⟨e,m-n,q,(active_iff he t e m q x.2 n hn hq).mpr hr,rfl⟩,
    (mem_tile _).mpr ⟨t,n,hn,(hit x (m-n) q e t n).mpr ⟨?_,hq⟩⟩⟩,?_⟩
  · rw [sub_add_cancel]
    exact hx
  rintro _ ⟨⟨b,h,r,ha,rfl⟩,hz⟩
  obtain ⟨u,j,hj,hz'⟩ := (mem_tile _).mp hz
  obtain ⟨h₁,h₂⟩ := (hit x h r b u j).mp hz'
  obtain ⟨ht,hm⟩ := Prod.mk_inj.mp (hx' (u,h+j) h₁)
  subst u
  have hh : h = m-(j:ℤ) := by omega
  subst h
  obtain ⟨hb,hn'⟩ := Prod.mk_inj.mp
    (hr' (b,j) ((active_iff he t b m r x.2 j hj h₂).mp ha))
  subst b
  subst j
  rw [hq' _ h₂]

theorem covers (he : Good E) : Covers paperTile (centers E) :=
  ⟨centers_countable E, Filter.Eventually.of_forall (pointwise he)⟩

theorem exists_cover (he : Good E) : ∃ A, Covers paperTile A := ⟨_,covers he⟩

end PlanarTiling.LiftTable
