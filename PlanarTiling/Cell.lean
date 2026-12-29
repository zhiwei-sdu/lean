import PlanarTiling.Columns
import PlanarTiling.Area
import PlanarTiling.Local

/-! Half-open representatives for a sheared lattice. The two bits in a
local address distinguish the two adjacent copies in each coordinate. -/
noncomputable section
namespace PlanarTiling.Cycle
open Set Masks

def wrap (h x : ℝ) := x - (⌊x/h⌋:ℝ)*h

variable {h : ℝ}

theorem wrap_in (hh : 0 < h) (x : ℝ) : wrap h x ∈ Ico 0 h := by
  have a := (le_div_iff₀ hh).mp (Int.floor_le (x/h))
  have b := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/h))
  unfold wrap
  constructor <;> linarith

theorem wrap_shift (hh : 0 < h) (x : ℝ) (n : ℤ) :
    wrap h (x - (n:ℝ)*h) = wrap h x := by
  unfold wrap
  rw [sub_div,mul_div_cancel_right₀ _ hh.ne',Int.floor_sub_intCast,Int.cast_sub]
  ring

theorem wrap_id (hh : 0 < h) {x : ℝ} (hx : x ∈ Ico 0 h) : wrap h x = x := by
  have eq : ⌊x/h⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_zero,zero_add]
    exact ⟨div_nonneg hx.1 hh.le,(div_lt_one hh).mpr hx.2⟩
  simp [wrap,eq]

theorem wrap_add (hh : 0 < h) (x y : ℝ) :
    wrap h (wrap h x + y) = wrap h (x+y) := by
  rw [show wrap h x + y = x+y - (⌊x/h⌋:ℝ)*h by unfold wrap; ring,wrap_shift hh]

def off (b : Bool) (x : ℝ) : ℝ := if b then x else 0

theorem side_exists {x : ℝ} (hx : x ∈ Ico (-h) h) :
    ∃ b, x + off b h ∈ Ico 0 h := by
  by_cases h : x < 0
  · exact ⟨true,by rw [off,if_pos rfl]; constructor <;> linarith [hx.1]⟩
  · exact ⟨false,by simpa [off] using (show x ∈ Ico 0 _ from ⟨le_of_not_gt h,hx.2⟩)⟩

theorem side_unique {x y : ℝ} {a b : Bool} (hx : x ∈ Ico 0 h) (hy : y ∈ Ico 0 h)
    (he : x - off a h = y - off b h) : a = b ∧ x = y := by
  cases a <;> cases b <;> simp [off] at he ⊢ <;> linarith [hx.1,hx.2,hy.1,hy.2]

structure Cell (Λ : Region) where
  d : ℝ
  s : ℝ
  h : ℝ
  wide : (N:ℝ) + 1 < d
  tall : 2 < h
  hor : Period Λ (d,s)
  ver : Period Λ (0,h)
  pts : Finset Plane
  mem : ∀ p, p ∈ pts ↔ p ∈ Λ ∧ p.1 ∈ Ico 0 d ∧ p.2 ∈ Ico 0 h

variable {Λ : Region}

theorem large_horizontal (hf : Full Λ) :
    ∃ d s : ℝ, (N:ℝ)+1 < d ∧ Period Λ (d,s) := by
  have h : ∃ v : Plane, v.1 ≠ 0 ∧ Period Λ v := by
    obtain ⟨u,v,hd,hu,hv⟩ := hf
    by_cases a : u.1 = 0
    · exact ⟨v,fun e => hd (by simp [det,a,e]),hv⟩
    · exact ⟨u,a,hu⟩
  have h' : ∃ v : Plane, 0 < v.1 ∧ Period Λ v := by
    obtain ⟨v,hv,hp⟩ := h
    rcases hv.lt_or_gt with l|l
    · exact ⟨-v,neg_pos.mpr l,hp.neg⟩
    · exact ⟨v,l,hp⟩
  obtain ⟨v,hv,hp⟩ := h'
  obtain ⟨n,hn⟩ := exists_nat_gt (((N:ℝ)+1)/v.1)
  refine ⟨((n:ℤ) • v).1,((n:ℤ) • v).2,?_,hp.int_mul n⟩
  rw [Prod.smul_fst,zsmul_eq_mul,Int.cast_natCast]
  exact (div_lt_iff₀ hv).mp hn

theorem make_cell (hc : Covers starTile Λ) (hf : Full Λ)
    (hh : 2 < h) (hp : Period Λ (0,h)) : ∃ B : Cell Λ, B.h = h := by
  obtain ⟨d,s,hd,hu⟩ := large_horizontal hf
  have hb : Bornology.IsBounded (Ico 0 d ×ˢ Ico 0 h) :=
    (isCompact_Icc.isBounded.subset Ico_subset_Icc_self).prod
      (isCompact_Icc.isBounded.subset Ico_subset_Icc_self)
  have fs := centers_finite star_admissible hc hb
  exact ⟨⟨d,s,h,hd,hh,hu,hp,fs.toFinset,fun _ => fs.mem_toFinset⟩,rfl⟩

namespace Cell
variable (B : Cell Λ)
abbrev Idx := ↥B.pts

theorem hpos : 0 < B.h := lt_trans (by norm_num) B.tall

theorem dpos : 0 < B.d := lt_trans (by positivity) B.wide

theorem rep (a : B.Idx) :
    a.val ∈ Λ ∧ a.val.1 ∈ Ico 0 B.d ∧ a.val.2 ∈ Ico 0 B.h :=
  (B.mem _).mp a.property

theorem wrap_mem (x y : ℝ) : (x,wrap B.h y) ∈ Λ ↔ (x,y) ∈ Λ := by
  have e : ((x,wrap B.h y):Plane) + ⌊y/B.h⌋ • ((0,B.h):Plane) = (x,y) := by
    ext <;> simp [wrap,zsmul_eq_mul]
  exact (B.ver.int_mul ⌊y/B.h⌋ _).trans (by rw [e])

theorem shift_mem (b : Bool) (x y : ℝ) :
    (x+off b B.d,y+off b B.s) ∈ Λ ↔ (x,y) ∈ Λ := by
  cases b
  · simp [off]
  · exact (B.hor (x,y)).symm

theorem down_mem (j : Bool) (x y : ℝ) :
    (x,y-off j B.h) ∈ Λ ↔ (x,y) ∈ Λ := by
  cases j
  · simp [off]
  · simpa [off,Prod.mk_add_mk] using (B.ver (x,y-B.h))

end Cell
end PlanarTiling.Cycle
