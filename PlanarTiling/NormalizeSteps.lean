import PlanarTiling.PeriodRelation

/-! Uniform reduction of an arbitrary product of nonzero steps
to a finite set of positive, pairwise incommensurable steps.
The reduced set works simultaneously for an entire family. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}

def Reduced (J : Finset ℝ) : Prop :=
  (∀ a ∈ J, 0 < a) ∧ ∀ a ∈ J, ∀ b ∈ J, Related a b → a = b

def Soluble (g : Y → ℝ → ℝ) : Prop :=
  ∃ J, Reduced J ∧ ∀ y, steps J (g y) = 0

theorem Reduced.mono (h : Reduced J) (hL : L ⊆ J) : Reduced L :=
  ⟨fun _ ha => h.1 _ (hL ha),fun _ ha _ hb => h.2 _ (hL ha) _ (hL hb)⟩

theorem Reduced.insert (h : Reduced J) (ha : 0 < a) (hn : ∀ b ∈ J, ¬Related a b) :
    Reduced (insert a J) := by
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ha
    exact h.1 _ hx
  intro x hx y hy he
  rcases Finset.mem_insert.mp hx with hx'|hx' <;> rcases Finset.mem_insert.mp hy with hy'|hy'
  · exact hx'.trans hy'.symm
  · exact (hn y hy' (hx' ▸ he)).elim
  · exact (hn x hx' (hy' ▸ he.symm)).elim
  exact h.2 _ hx' _ hy' he

theorem soluble_zero (hg : ∀ y, g y = 0) : Soluble g :=
  ⟨∅,by simp [Reduced],fun y => by rw [hg y,steps_zero]⟩

theorem soluble_positive (hg : ∀ y, Tame (g y)) (ha : 0 < a)
    (h : Soluble (fun y => jump a (g y))) : Soluble g := by
  classical
  obtain ⟨J,hJ,h⟩ := h
  by_cases hh : ∃ b ∈ J, Related a b
  · obtain ⟨b,hb,hr⟩ := hh
    obtain ⟨t,ht,h₁,h₂⟩ := hr.common ha.ne'
    obtain ⟨n,hn⟩ := h₂
    have hnr (x) (hx : x ∈ J.erase b) : ¬ Related t x := by
      intro he
      obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
      exact hne (hJ.2 x hx' b hb (he.symm.trans (related_multiple ht hn).symm))
    have hne : t ∉ J.erase b := fun h' => hnr t h' (related_refl _)
    refine ⟨insert t (J.erase b),(hJ.mono (Finset.erase_subset b J)).insert ht hnr,?_⟩
    intro y
    rw [steps_insert hne]
    have he : steps J (jump a (g y)) = 0 := h y
    rw [steps_comm,split_steps hb] at he
    exact common_jump (tame_steps (hg y) _).bdd he h₁ ⟨n,hn⟩
  push Not at hh
  have hne : a ∉ J := fun h' => hh a h' (related_refl _)
  refine ⟨insert a J,hJ.insert ha hh,fun y => ?_⟩
  rw [steps_insert hne,← steps_comm]
  exact h y

theorem soluble_step (hg : ∀ y, Tame (g y)) (ha : a ≠ 0)
    (h : Soluble (fun y => jump a (g y))) : Soluble g := by
  rcases lt_or_gt_of_ne ha with h₁|h₁
  · obtain ⟨J,hJ,h⟩ := h
    refine soluble_positive hg (neg_pos.mpr h₁) ⟨J,hJ,fun y => ?_⟩
    rw [steps_comm,jump_period]
    apply Periodic.neg
    rw [← jump_period,← steps_comm]
    exact h y
  exact soluble_positive hg h₁ h

end PlanarTiling.LineMass
