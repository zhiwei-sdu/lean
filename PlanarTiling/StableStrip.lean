import PlanarTiling.StripAssembly
import PlanarTiling.ChangePresentation
import PlanarTiling.GraphPeriods

/-! A precise sufficient input for Theorem A at the end of Section 11.
No common period or rational ratio between labels is assumed. -/
noncomputable section
namespace PlanarTiling
open Set Function MeasureTheory

def NormalForm (Ω : Region) : Prop :=
  ∃ Λ, Covers Ω Λ ∧ ∃ P : Presentation, P.Realizes Λ

theorem NormalForm.pull {Ω : Region} (e : Change) (h : NormalForm (e '' Ω)) :
    NormalForm Ω := by
  obtain ⟨Λ,hc,P,hP⟩ := h
  have h' := Change.covers e.symm hc
  rw [image_image,show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at h'
  exact ⟨_,h',Change.presentation e.symm hP⟩

def StableStrips (Ω : Region) : Prop :=
  ∃ (e : Change) (T : ℝ) (I : Type) (_ : Fintype I) (R : I → Set ℝ),
    0 < T ∧ Strip.Partition R ∧ ∀ i,
       Strip.Source (e '' Ω) (R i) T ∨ Strip.Periodized (e '' Ω) (R i) T

theorem StableStrips.normal {Ω : Region} (h : StableStrips Ω) (ha : Admissible Ω) :
    NormalForm Ω := by
  obtain ⟨e,T,I,hI,R,ht,hp,hs⟩ := h
  exact NormalForm.pull e (Strip.combine (Change.admissible e ha) ht hp hs)

def StableReduction : Prop :=
  ∀ Ω, Tile Ω → (∀ Λ, Covers Ω Λ → ¬ FLC Λ) → StableStrips Ω

theorem A_of_stable (h : StableReduction) : TheoremA := by
  intro Ω ht
  by_cases hf : ∃ Λ, Covers Ω Λ ∧ FLC Λ
  · obtain ⟨Λ,hc,hp⟩ := (periodic_iff_flc ht.1).mpr hf
    exact ⟨Λ,hc,full_realizes ht.1 hc hp⟩
  · exact (h Ω ht (fun Λ hc hl => hf ⟨Λ,hc,hl⟩)).normal ht.1

end PlanarTiling
