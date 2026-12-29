import PlanarTiling.LinePeriods

/-! A uniform finite list of positive periods for columns which
tile even a single non-null section. The same list works for
arbitrary complements of a single tile. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open LinearWindow
open scoped Pointwise

def levels (A : Region) (b : ℝ) := {y : ℝ | (b,y) ∈ A}
def Sections (U Z : Set ℝ) : Prop := ∀ᵐ y ∂volume, ∃! z : ℝ, z ∈ Z ∧ y-z ∈ U
def Repeats (Z : Set ℝ) (t : ℝ) : Prop := ∀ y, y ∈ Z ↔ y+t ∈ Z

def vertDiff (Ω : Region) := {y : ℝ | ((0,y) : Plane) ∈ attainable Ω}

theorem vertical_local (ha : Admissible Ω) : LocFinite (vertDiff Ω) := by
  intro W hw
  have hb : Bornology.IsBounded ((Prod.mk (0:ℝ)) '' W) :=
    (hw.isCompact_closure.image (continuous_const.prodMk continuous_id')).isBounded.subset
      (image_mono subset_closure)
  apply ((radial_local ha axis_ne _ hb).image Prod.snd).subset
  rintro y ⟨hy,hw'⟩
  exact ⟨(0,y),⟨⟨hy,(axis_zero _).mpr rfl⟩,mem_image_of_mem _ hw'⟩,rfl⟩

theorem level_diffs (hc : Covers Ω A) (b : ℝ) :
    levels A b - levels A b ⊆ vertDiff Ω := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change ((0,x-y) : Plane) ∈ attainable Ω
  rw [show ((0,x-y) : Plane) = (b,x)-(b,y) by simp]
  exact difference_mem hc hx hy

theorem level_flc (ha : Admissible Ω) (hc : Covers Ω A) (b : ℝ) :
    FLC (levels A b) := (vertical_local ha).mono (level_diffs hc b)

open Classical in
def light (U : Set ℝ) (z : ℝ) : ℝ := if z ∈ U then 1 else 0

theorem light_on (h : x ∈ S) : light S x = 1 := if_pos h
theorem light_off (h : x ∉ S) : light S x = 0 := if_neg h
theorem light_support (S : Set ℝ) : support (light S) = S := by
  ext x
  simp [mem_support,light]

theorem Sections.constant (h : Sections S T) : Constant (light S) (light T) 1 := by
  filter_upwards [h] with y hy
  obtain ⟨z,⟨hz,he⟩,hu⟩ := hy
  rw [LinearWindow.sum,finsum_eq_single _ z,light_on hz,light_on he,one_mul]
  intro w hn
  by_cases hw : w ∈ T
  · rw [light_off (show y-w ∉ S from fun hh => hn (hu _ ⟨hw,hh⟩)),mul_zero]
  rw [light_off hw,zero_mul]

theorem column_steps (ha : Admissible Ω) :
    ∃ P : Set ℝ, P.Finite ∧ (∀ t ∈ P, 0 < t) ∧
      ∀ A, Covers Ω A → ∀ b x, x ∈ foot Ω → Sections (levels Ω x) (levels A b) →
        ∃ t ∈ P, Repeats (levels A b) t := by
  classical
  obtain ⟨L,hL,hb⟩ := ha.1.subset_ball_lt 0 0
  obtain ⟨P,hP,hp,he⟩ := period_list _ ({0,1} : Set ℝ) (vertical_local ha) (by simp) L
  refine ⟨P,hP,hp,?_⟩
  intro A hc b x hx hs
  have hk : Kernel (light (levels Ω x)) L := by
    refine ⟨hL,?_,(foot_iff.mp hx).mono fun y hy => ?_⟩
    · rw [light_support]
      intro y hy
      have hh := hb (show (x,y) ∈ Ω from hy)
      rw [mem_ball,Prod.dist_eq,max_lt_iff] at hh
      exact hh.2
    rw [light_on (show y ∈ levels Ω x from hy)]
    exact one_ne_zero
  have hv : range (light (levels A b)) ⊆ ({0,1} : Set ℝ) := by
    rintro _ ⟨y,rfl⟩
    unfold light
    split <;> simp
  have hn : light (levels A b) ≠ 0 := by
    obtain ⟨_,z,⟨hz,_⟩,_⟩ := hs.exists
    exact fun h => one_ne_zero ((light_on hz).symm.trans (congrFun h z))
  obtain ⟨t,ht,ht'⟩ := he _ _ hk hv (by rw [light_support]; exact level_diffs hc b) hn _ hs.constant
  refine ⟨t,ht,fun y => ?_⟩
  have heq := ht' y
  have eq : ∀ z, z ∈ levels A b ↔ light (levels A b) z ≠ 0 := by
    intro z
    rw [← mem_support,light_support]
  rw [eq,eq (y+t),heq]

end PlanarTiling.Project
