import PlanarTiling.GridAssembly
import PlanarTiling.BorelTile
import PlanarTiling.RotateSplit
import PlanarTiling.TwoComponents
import PlanarTiling.CountComponents

/-! Two sufficient projection statements. The second case quantifies
over all covers after every invertible linear change. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}


def NoTwo (Ω : Region) : Prop :=
  ∀ (e : Change) (A : Region), Covers (e '' Ω) A → ¬TwoLong (e '' Ω) (cols A)

def FLCProjectionTask : Prop :=
  ∀ Ω, Admissible Ω → MeasurableSet Ω →
    (∃ A, Covers Ω A ∧ FLC (cols A)) → GoodProjection Ω

def SingleProjectionTask : Prop :=
  ∀ Ω, Admissible Ω → MeasurableSet Ω → NoTwo Ω →
    (∃ A, Covers Ω A ∧ LocFinite (cols A) ∧ ∃ b, Isolated Ω (cols A) b) →
    GoodProjection Ω

theorem NoTwo.change (h : NoTwo Ω) (e : Change) : NoTwo (e '' Ω) := by
  intro f B
  rw [image_image]
  exact h (e.trans f) B

theorem measurable_change (hm : MeasurableSet Ω) (e : Change) : MeasurableSet (e '' Ω) := by
  rw [Change.image]
  exact hm.preimage e.symm.continuous.measurable

theorem normal_of_projection_tasks (h₁ : FLCProjectionTask) (h₂ : SingleProjectionTask)
    (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A) : NormalForm Ω := by
  by_cases hf : FLC A
  · obtain ⟨B,hB,hp⟩ := (periodic_iff_flc ha).mpr ⟨A,hc,hf⟩
    exact ⟨B,hB,full_realizes ha hB hp⟩
  by_cases hn : NoTwo Ω
  · obtain ⟨e,hs,_⟩ := orient_nonflc ha hc hf
    have ha' := Change.admissible e ha
    have hm' := measurable_change hm e
    rcases split_or_two ha' hm' hs with ⟨B,hB,hT⟩|hl
    · exact (hn e B hB hT).elim
    exact NormalForm.pull e ((h₂ _ ha' hm' (hn.change e) hl).normal ha' hm')
  unfold NoTwo at hn
  push Not at hn
  obtain ⟨e,B,hB,hT⟩ := hn
  have ha' := Change.admissible e ha
  have hm' := measurable_change hm e
  have hv := cor83 ha' hm' hB hT
  exact NormalForm.pull e ((h₁ _ ha' hm' ⟨B,hB,hv⟩).normal ha' hm')

theorem A_of_projection_tasks (h₁ : FLCProjectionTask) (h₂ : SingleProjectionTask) :
    TheoremA := by
  rintro Ω ⟨ha,A,hc⟩
  obtain ⟨V,_,hm,ha',_,he⟩ := borel_subtile ha
  obtain ⟨B,hB,hP⟩ := normal_of_projection_tasks h₁ h₂ ha' hm ((he A).mpr hc)
  exact ⟨B,(he B).mp hB,hP⟩

end PlanarTiling.Project
