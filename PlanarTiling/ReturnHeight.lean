import PlanarTiling.VerticalVector
import PlanarTiling.Gaps
import PlanarTiling.CountCols

/-! A finite-coset carrier permits a return on one fixed vertical
line. Only a neighborhood of that line is compared. -/
noncomputable section
namespace PlanarTiling.Shift
open Function Set Corner Masks
open scoped Pointwise
variable {Λ : Region} {u v : Plane}

theorem translated_cover {Ω : Region} (hc : Covers Ω Λ) (a : Plane) :
    Covers Ω {x | x+a ∈ Λ} := by
  refine ⟨(hc.1.image (fun x => x-a)).mono ?_,?_⟩
  · intro x hx
    exact ⟨x+a,hx,add_sub_cancel_right _ _⟩
  filter_upwards [(plane_translate (-a)).quasiMeasurePreserving.ae hc.2] with x hx
  rw [sub_neg_eq_add] at hx
  obtain ⟨z,⟨hz,hz'⟩,hu⟩ := hx
  refine ⟨z-a,⟨show z-a+a ∈ Λ by rwa [sub_add_cancel],by rwa [sub_sub_eq_add_sub]⟩,?_⟩
  rintro w ⟨h1,h2⟩
  exact eq_sub_iff_add_eq.mpr (hu _ ⟨h1,by rwa [add_sub_add_right_eq_sub]⟩)

theorem vertical_return (hc : Covers starTile Λ) (hd : det u v ≠ 0)
    (h : CosetCover Λ u v) {W : Region} (hw : Bornology.IsBounded W) :
    ∃ (t : ℝ) (Γ : Region), 2 < t ∧ (0,t) ∈ lattice u v ∧ Covers starTile Γ ∧
      ∀ x ∈ W, (x ∈ Γ ↔ x+((0,t) : Plane) ∈ Γ) := by
  obtain ⟨r,hr,hm⟩ := lattice_vertical hc hd h
  let A := {x : Plane | x ∈ lattice u v ∧ x.1 = 0}
  have he : ∀ b : ℝ, ∃ x ∈ A, b < x.2 := by
    intro b
    obtain ⟨n,hn⟩ := exists_nat_gt (b/r)
    have hn' : (n:ℤ) • ((0,r) : Plane) = ((0,(n:ℝ)*r) : Plane) := by
      ext <;> simp [zsmul_eq_mul]
    have h' := (spanL u v).zsmul_mem hm (n:ℤ)
    rw [hn'] at h'
    exact ⟨_,⟨h',rfl⟩,(div_lt_iff₀ hr).mp hn⟩
  have hf := (coset_saturation hd h W hw).powerset
  have ht : MapsTo (pointed Λ W) A (𝒫 ((Λ - lattice u v) ∩ W)) := by
    rintro a ⟨ha,_⟩ x ⟨h1,h2⟩
    exact ⟨⟨x+a,h2,a,ha,add_sub_cancel_right _ _⟩,h1⟩
  obtain ⟨a,ha,b,hb,eq,hgt⟩ := far_pair Prod.snd he _ hf ht 2
  have hv : ((0,b.2-a.2) : Plane) = b-a := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,ha.2,hb.2,sub_self]
  refine ⟨b.2-a.2,_,hgt,by rw [hv]; exact (spanL u v).sub_mem hb.1 ha.1,
    translated_cover hc a,?_⟩
  intro x hx
  have he' : x ∈ pointed Λ W a ↔ x ∈ pointed Λ W b := by rw [eq]
  rw [hv]
  change x+a ∈ Λ ↔ x+(b-a)+a ∈ Λ
  rw [add_assoc,sub_add_cancel]
  simpa only [pointed,mem_setOf_eq,hx,true_and] using he'

def sliceZone := Icc (-((N:ℝ)+1)) 0

theorem star_slice_bound {x : Plane} {y : ℝ} (hx : ((0,y) : Plane)-x ∈ starTile) :
    x.1 ∈ sliceZone ∧ 0 ≤ y-x.2 ∧ y-x.2 < 2 := by
  obtain ⟨⟨⟨b,n⟩,j⟩,hi⟩ := (rect_exists _).mp hx
  let l : Cycle.Lane := ⟨b,n⟩
  have h1 : Cycle.west l ≤ 0-x.1 ∧ 0-x.1 < Cycle.east l := hi.1
  have h2 : bottom b n j ≤ y-x.2 ∧ y-x.2 < topY b n j := hi.2
  obtain ⟨hw,_,he⟩ := Cycle.lane_bounds l
  obtain ⟨ha,_,hb⟩ := column_heights b n (Col.le n) j
  have h3 : 0 ≤ height b ∧ height b ≤ 1 := by cases b <;> simp [height]
  exact ⟨⟨by linarith [h1.2],by linarith [h1.1]⟩,
    by linarith [h3.1,h2.1],by linarith [h3.2,h2.2]⟩

end PlanarTiling.Shift
