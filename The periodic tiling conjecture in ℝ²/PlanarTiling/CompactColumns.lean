import PlanarTiling.CompactRectangles
import PlanarTiling.Sharp

/-!
# Unmerged columns for counting in a period cell

The second interval is empty except at N. It is retained to make
the index sets uniform in the finite vertical sums.
-/
noncomputable section
namespace PlanarTiling.CompactMasks
open Set Mixed

abbrev Col (t : Bool) := ↥(indices t).toFinset
abbrev RectIndex := (Σ t : Bool, Col t) × Bool

theorem cardCol (t : Bool) : Fintype.card (Col t) = 210 := by
  rw [Fintype.card_coe]
  cases t
  · exact (List.toFinset_card_of_nodup both_nodup.1).trans counts.1
  · exact (List.toFinset_card_of_nodup both_nodup.2).trans counts.2

theorem col_data {t : Bool} (n : Col t) : n.val ≤ N ∧ baseIndex n < 4*k := by
  have aux (b d : ℕ) (hb : b < 4*k) (ha : 4 ∣ b) (hd : d ≤ 2) (he : column b d = n) :
      n.val ≤ N ∧ baseIndex n < 4*k := by
    rw [← he,recover_base hb ha hd]
    refine ⟨?_,hb⟩
    unfold column N
    split <;> nlinarith
  have h := List.mem_toFinset.mp n.property
  cases t
  · obtain ⟨b,hb,d,hd,he⟩ := (mem₀ _).mp h
    exact aux b d hb.1 hb.2.1 (by omega) he
  obtain ⟨b,hb,d,hd,he⟩ := (mem₁ _).mp h
  exact aux b d hb.1 hb.2.1 (by omega) he

theorem Col.le {t : Bool} (n : Col t) : n.val ≤ N := (col_data n).1

def bottom (t : Bool) (n : ℕ) (j : Bool) :=
  if j then (if n = N then cutLo else 0) else lo t n
def topY (t : Bool) (n : ℕ) (j : Bool) :=
  if j then (if n = N then cutHi else 0) else hi t n

theorem heightSum (t : Bool) (n : ℕ) :
    (topY t n false - bottom t n false) + (topY t n true - bottom t n true) = 1/(D:ℝ) := by
  simp only [topY,bottom,Bool.false_eq_true,if_false,if_true,hi,lo,cutHi,cutLo]
  split <;> ring

theorem column_heights (t : Bool) (n : Col t) (j : Bool) :
    0 ≤ bottom t n j ∧ bottom t n j ≤ topY t n j ∧ topY t n j ≤ 2 := by
  have h₁ := alpha_range
  have h₂ : (baseIndex n:ℝ) < 4*k := by exact_mod_cast (col_data n).2
  have h₃ : (cellIndex t n:ℝ) < D := by exact_mod_cast (cell_rule t n).1
  have h₄ : (0:ℝ) ≤ baseIndex n := Nat.cast_nonneg _
  have h₅ : (0:ℝ) ≤ cellIndex t n := Nat.cast_nonneg _
  have h₆ := mul_le_of_le_one_left h₄ h₁.2.le
  have h₇ := mul_nonneg h₁.1.le h₄
  unfold bottom topY lo hi shift cutLo cutHi
  have hb : (baseIndex n:ℝ) < 44100 := by simpa only [show (4:ℝ) * k = 44100 by norm_num [k]] using h₂
  have hc : (cellIndex t n:ℝ) < 22050 := by simpa only [show (D:ℝ) = 22050 by norm_num [D,k]] using h₃
  norm_num [D,k]
  split_ifs <;> constructor <;> first | linarith | (constructor <;> linarith)

def xl (i : RectIndex) := leftX i.1.1 i.1.2
def xr (i : RectIndex) := rightX i.1.1 i.1.2
def yl (i : RectIndex) := bottom i.1.1 i.1.2 i.2
def yr (i : RectIndex) := topY i.1.1 i.1.2 i.2
def rect (i : RectIndex) := box (xl i) (xr i) (yl i) (yr i)


theorem rect_exists (x : Plane) : x ∈ paperTile ↔ ∃ i, x ∈ rect i := by
  have aux (t : Bool) (n : Col t) : x ∈ slab t n ↔ ∃ j : Bool, x ∈ rect (⟨t,n⟩,j) := by
    by_cases hn : n.val = N <;>
      simp [rect,box,xl,xr,yl,yr,slab,vertical,topY,bottom,hn,Bool.exists_bool,
        ← and_or_left]
  have h (t : Bool) : x ∈ stripFamily t ↔ ∃ n : Col t, x ∈ slab t n := by
    simp only [stripFamily,mem_iUnion,Subtype.exists,exists_prop]
  simp only [paperTile,mem_union,h,aux,RectIndex,Prod.exists,Sigma.exists,Bool.exists_bool]

set_option maxHeartbeats 800000 in
theorem rect_unique {x : Plane} {i j : RectIndex} (hi : x ∈ rect i) (hj : x ∈ rect j) :
    i = j := by
  have inside {p : RectIndex} (h : x ∈ rect p) : x ∈ slab p.1.1 p.1.2 := by
    obtain ⟨⟨t,n⟩,b⟩ := p
    refine ⟨h.1,?_⟩
    have h' := h.2
    cases b
    · exact Or.inl h'
    by_cases he : n.val = N
    · right
      simpa [vertical,yl,yr,bottom,topY,he] using h'
    simp [yl,yr,bottom,topY,he] at h'
  obtain ⟨⟨t,n⟩,b⟩ := i
  obtain ⟨⟨u,m⟩,c⟩ := j
  have e : n.val = m.val ∧ t = u := slab_unique (inside hi) (inside hj)
  obtain ⟨h,rfl⟩ := e
  obtain rfl := Subtype.ext h
  have hs : 1/(D:ℝ) ≤ cutLo :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg k)) positive_D.le
  rw [one_div] at hs
  have a := hi.2
  have d := hj.2
  by_cases he : n.val = N <;> cases b <;> cases c <;> first | rfl |
    (simp [yl,yr,topY,bottom,CompactMasks.hi,lo,he] at a d <;> linarith)

end PlanarTiling.CompactMasks
