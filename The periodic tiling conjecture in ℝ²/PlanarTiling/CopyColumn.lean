import PlanarTiling.ComponentPartition

/-! The same isolated column can be used at every isolated
abscissa. The exceptional sets of all copies can be removed
simultaneously because the projection is countable. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

def AtColumn (Ω : Region) (Z : Set ℝ) (b : ℝ) (p : Plane) : Prop :=
  (p.1-b ∈ foot Ω ↔ ∃ z ∈ Z, p-(b,z) ∈ Ω) ∧
    ∀ z ∈ Z, ∀ w ∈ Z, p-(b,z) ∈ Ω → p-(b,w) ∈ Ω → z = w

theorem at_lone (hp : Typical Ω A p) (hi : Isolated Ω (cols A) b) :
    AtColumn Ω (levels A b) b p := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hx
    obtain ⟨⟨x,y⟩,⟨ha,ha'⟩,_⟩ := hp.2.2
    have hx' : x = b := (hp.band_iff hi ha ha').mp ⟨b,rfl,hx⟩
    subst x
    exact ⟨y,ha,ha'⟩
  · rintro ⟨z,hz,he⟩
    exact hp.2.1 ⟨(b,z),hz⟩ he
  intro z hz w hw he he'
  exact congrArg Prod.snd (hp.2.2.unique ⟨hz,he⟩ ⟨hw,he'⟩)

theorem copy_lone (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hi : Isolated Ω (cols A) b) (a : ℝ) :
    ∀ᵐ p ∂volume, AtColumn Ω (levels A b) a p := by
  let v : Plane := (a-b,0)
  filter_upwards [(plane_translate v).quasiMeasurePreserving.ae (typical_ae hm hc)]
    with p hp
  have he (z : ℝ) : p-v-(b,z) = p-(a,z) := by
    ext <;> simp only [v,Prod.fst_sub,Prod.snd_sub] <;> ring
  have he' : (p-v).1-b = p.1-a := by
    simp only [v,Prod.fst_sub]
    ring
  simpa only [AtColumn,he,he'] using at_lone hp hi

def HitLaw (Ω A : Region) (U : Set ℝ) (p : Plane) : Prop :=
  (p.1 ∈ U ↔ ∃ a ∈ A, p-a ∈ Ω) ∧ ∀ a ∈ A, ∀ b ∈ A, p-a ∈ Ω → p-b ∈ Ω → a = b

theorem copied_law (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hi : Isolated Ω (cols A) b) :
    ∀ᵐ p ∂volume, HitLaw Ω ((lone Ω (cols A)) ×ˢ levels A b) (band Ω (lone Ω (cols A))) p := by
  let J := lone Ω (cols A)
  letI := ((hc.1.image Prod.fst).mono (lone_subset Ω (cols A))).to_subtype
  filter_upwards [typical_ae hm hc,ae_all_iff.mpr fun a : ↥J => copy_lone hm hc hi a.val]
    with p hp he
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨a,ha,hx⟩
    obtain ⟨z,hz,hy⟩ := (he ⟨a,ha⟩).1.mp hx
    exact ⟨(a,z),⟨ha,hz⟩,hy⟩
  · rintro ⟨⟨a,z⟩,⟨ha,hz⟩,hy⟩
    exact ⟨a,ha,(he ⟨a,ha⟩).1.mpr ⟨z,hz,hy⟩⟩
  rintro ⟨a,z⟩ ⟨ha,hz⟩ ⟨u,w⟩ ⟨hu,hw⟩ h₁ h₂
  have ia : Isolated Ω (cols A) a := ha
  have iu : Isolated Ω (cols A) u := hu
  have h₃ := (he ⟨a,ha⟩).1.mpr ⟨z,hz,h₁⟩
  have h₄ := (he ⟨u,hu⟩).1.mpr ⟨w,hw,h₂⟩
  obtain ⟨c,hc',hc''⟩ := ia.mem
  obtain ⟨d,hd',hd''⟩ := iu.mem
  have ht : Touch Ω a u := by
    rw [← hc'',← hd'']
    exact hp.1 ⟨c,hc'⟩ ⟨d,hd'⟩ (hc''.symm ▸ h₃) (hd''.symm ▸ h₄)
  have eq : u = a := ia.2 a rfl u iu.mem ht
  clear hd''
  subst u
  exact Prod.ext rfl ((he ⟨a,ha⟩).2 z hz w hw h₁ h₂)

end PlanarTiling.Project
