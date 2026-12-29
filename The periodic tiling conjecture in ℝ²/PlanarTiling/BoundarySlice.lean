import PlanarTiling.ExtremeColumn

/-! On a positive family of lines near an essential edge, only
the extreme column can contribute. It therefore tiles a genuine
non-null section, giving a period from the uniform finite list. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open LinearWindow

theorem Extreme.first {Q : ℝ → Prop} (h : Extreme S b) (hs : S.Countable)
    (hb : Bornology.IsBounded {x | Q x}) (hp : ∃ᵐ x ∂volume, Q x) :
    ∃ᵐ x ∂volume, Q x ∧ ∀ a ∈ S, a ≠ b → ¬ Q (x+b-a) := by
  obtain ⟨_,σ,δ,_,hd,he⟩ := h
  let D := (fun a => a-b) '' (S \ {b})
  have hc : D.Countable := (hs.mono diff_subset).image _
  have hD : ∀ d ∈ D, δ ≤ σ*d := by
    rintro _ ⟨a,⟨ha,ha'⟩,rfl⟩
    exact he a ha ha'
  refine (first_live hb hp σ hd hc hD).mono fun x hx => ⟨hx.1,?_⟩
  intro a ha hn
  rw [show x+b-a = x-(a-b) by abel]
  exact hx.2 _ ⟨a,⟨ha,hn⟩,rfl⟩

theorem line_typical (hm : MeasurableSet Ω) (hc : Covers Ω A) (b : ℝ) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume, Typical Ω A (x+b,y) := by
  have he := Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (typical_ae hm hc)
  simpa only [sub_neg_eq_add] using
    (measurePreserving_sub_right volume (-b)).quasiMeasurePreserving.ae he

theorem alone_section (h : Block Ω (cols A) S) (hb : b ∈ S)
    (hx : x ∈ foot Ω) (hn : ∀ a ∈ S, a ≠ b → x+b-a ∉ foot Ω)
    (he : ∀ᵐ y : ℝ ∂volume, Typical Ω A (x+b,y)) :
    Sections (levels Ω x) (levels A b) := by
  filter_upwards [he] with y hy
  obtain ⟨p,⟨hp,hp'⟩,hu⟩ := hy.2.2
  have hb' : p.1 ∈ S := (hy.band_iff h hp hp').mp ⟨b,hb,by simpa using hx⟩
  have hp₁ : p.1 = b := by_contra fun h' => hn _ hb' h' (hy.2.1 ⟨p,hp⟩ hp')
  obtain ⟨u,z⟩ := p
  change u = b at hp₁
  subst u
  refine ⟨z,⟨hp,?_⟩,?_⟩
  · change ((x+b)-b,y-z) ∈ Ω at hp'
    rwa [add_sub_cancel_right] at hp'
  rintro t ⟨ht,ht'⟩
  refine congrArg Prod.snd (hu (b,t) ⟨ht,?_⟩)
  change (x+b-b,y-t) ∈ Ω
  rwa [add_sub_cancel_right]

theorem Block.edge_section (h : Block Ω (cols A) S) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : Covers Ω A) (hb : Extreme S b) :
    ∃ x ∈ foot Ω, Sections (levels Ω x) (levels A b) := by
  have hs := (hc.1.image Prod.fst).mono h.1
  have hp : ∃ᵐ x ∂volume, x ∈ foot Ω := frequently_ae_iff.mpr (foot_pos hm ha).ne'
  obtain ⟨x,⟨hx,hn⟩,he⟩ := ((hb.first hs (foot_bounded ha) hp).and_eventually
    (line_typical hm hc b)).exists
  exact ⟨x,hx,alone_section h hb.1 hx hn he⟩

theorem edge_steps (ha : Admissible Ω) (hm : MeasurableSet Ω) :
    ∃ P : Set ℝ, P.Finite ∧ (∀ t ∈ P, 0 < t) ∧
      ∀ A, Covers Ω A → ∀ S, Block Ω (cols A) S →
        ∀ b, Extreme S b → ∃ t ∈ P, Repeats (levels A b) t := by
  obtain ⟨P,hP,hp,he⟩ := column_steps ha
  refine ⟨P,hP,hp,?_⟩
  intro A hc S h b hb
  obtain ⟨x,hx,hs⟩ := h.edge_section ha hm hc hb
  exact he A hc b x hx hs

end PlanarTiling.Project
