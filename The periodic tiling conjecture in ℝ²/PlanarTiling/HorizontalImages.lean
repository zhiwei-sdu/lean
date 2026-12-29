import PlanarTiling.DetectionInterval

/-! Passing from restricted planar differences to the finite local
complexity of the projected support uses the detection interval.
Bounded horizontal difference alone does not bound vertical distance. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}

theorem image_stability {B E : Region} (h : LocalImages horizontal A)
    (he : E.Finite) (hb : B ⊆ A+E) : LocalImages horizontal B := by
  intro W hw
  have hf := he.sub he
  have h' := h (W-(E-E)) (hw.sub hf.isBounded)
  apply (h'.add (hf.image horizontal)).subset
  rintro _ ⟨_,⟨⟨p,hp,q,hq,rfl⟩,hw'⟩,rfl⟩
  obtain ⟨a,ha,b,hb',rfl⟩ := hb hp
  obtain ⟨c,hc,d,hd,rfl⟩ := hb hq
  have hx : a-c ∈ W-(E-E) :=
    ⟨_,hw',_,sub_mem_sub hb' hd,by dsimp only; abel⟩
  exact ⟨_,mem_image_of_mem _ ⟨sub_mem_sub ha hc,hx⟩,_,mem_image_of_mem _ (sub_mem_sub hb' hd),
    by dsimp only; rw [← map_add,sub_add_sub_comm]⟩

theorem piece_images (h : LocalImages horizontal (support M)) (s : Finset Plane)
    (d : Plane → Plane) : LocalImages horizontal (support (Shift.piece M s d)) := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty]
  | @insert i t hi ih =>
    rw [piece_insert M d hi]
    apply image_stability ih (show ({(0:Plane),-d i} : Region).Finite by simp)
    intro z hz
    rw [mem_support,delta_apply] at hz
    by_cases he : Shift.piece M t d z = 0
    · have hn : Shift.piece M t d (z+d i) ≠ 0 := fun h => hz (by rw [he,h,sub_self])
      exact ⟨_,hn,-d i,by simp,add_neg_cancel_right _ _⟩
    exact ⟨z,he,0,by simp,add_zero _⟩

theorem finite_rate_support (h : LocalImages horizontal (support M))
    (he : Soluble (row (realOf M))) : FLC (support (rate (realOf M))) := by
  obtain ⟨R,hR⟩ := detection_interval he
  have hx {a} (ha : a ∈ support (rate (realOf M))) :
      ∃ z ∈ Icc 0 R, (a,z) ∈ support M := by
    have hn : row (realOf M) a ≠ 0 := fun he => ha (by rw [rate,he,density_zero])
    obtain ⟨z,hz,hz'⟩ := hR _ hn
    exact ⟨z,hz,fun h' => hz' (by simp only [row,realOf,h',Int.cast_zero])⟩
  intro W hw
  have hb := (isCompact_Icc (a := (0:ℝ)) (b := R)).isBounded
  apply (h _ (hw.prod (hb.sub hb))).subset
  rintro _ ⟨⟨x,hx',y,hy,rfl⟩,hW⟩
  obtain ⟨a,ha,ha'⟩ := hx hx'
  obtain ⟨b,hb,hb'⟩ := hx hy
  exact ⟨(x,a)-(y,b),⟨sub_mem_sub ha' hb',hW,sub_mem_sub ha hb⟩,rfl⟩

end PlanarTiling.LineMass
