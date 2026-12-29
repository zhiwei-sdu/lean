import PlanarTiling.TameLimits

/-! A translation-bounded locally finite solution of a product of
one-dimensional differences is a sum of periodic rows. Each row
is the exact eventual value along its own progression. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
variable {J L : Finset ℝ} {Y : Type*} {g : Y → ℝ → ℝ}
variable {u : ℝ → ℝ → ℝ}

theorem steps_sum (J L : Finset ℝ) (u : ℝ → ℝ → ℝ) :
    steps J (∑ a ∈ L, u a) = ∑ a ∈ L, steps J (u a) := by
  induction J using Finset.induction_on with
  | empty => simp only [steps_empty]
  | @insert i s hi ih =>
    simp only [steps_insert hi,ih]
    funext x
    simp only [jump,Finset.sum_apply,Finset.sum_sub_distrib]

def Expansion (J : Finset ℝ) (w : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ a ∈ J, FinalValues w a (u a) ∧ Tame (u a)) ∧ w = ∑ a ∈ J, u a

theorem Expansion.sparse (h : Expansion J w u) (hJ : Reduced J)
    (ha : a ≠ 0) (hn : ∀ b ∈ J, ¬ Related a b) : Sparse w a := by
  rw [h.2]
  exact sparse_sum (fun b hb => periodic_sparse (h.1 b hb).2.1 (h.1 b hb).1.period
    (hJ.1 _ hb) ha (hn _ hb))

theorem assemble_values (hJ : Reduced J) (hk : steps J w = 0)
    (h : ∀ a ∈ J, FinalValues w a (u a) ∧ Tame (u a)) : Expansion J w u := by
  refine ⟨h,sub_eq_zero.mp ?_⟩
  apply final_zero (J := J)
  · rw [steps_sub,hk,steps_sum,Finset.sum_eq_zero (fun a ha =>
      steps_period ha (h a ha).1.period),sub_self]
  intro a ha x
  have he (b : ℝ) (hb : b ∈ J.erase a) : ∀ᶠ n in atTop, u b (ray x a n) = 0 := by
    obtain ⟨hne,hb'⟩ := Finset.mem_erase.mp hb
    exact (periodic_sparse (h b hb').2.1 (h b hb').1.period (hJ.1 b hb')
      (hJ.1 a ha).ne' (fun hr => hne (hJ.2 _ ha _ hb' hr).symm)).1 x
  filter_upwards [(h a ha).1 x,(J.erase a).eventually_all.mpr he] with n hn he'
  rw [Pi.sub_apply,Finset.sum_apply,← Finset.add_sum_erase _ _ ha,Finset.sum_eq_zero he',
    add_zero,show u a (ray x a n) = u a x from (h a ha).1.period.nat_mul n x,hn,sub_self]
  rfl

theorem decomposition (hJ : Reduced J) (hw : Tame w) (hk : steps J w = 0) :
    ∃ u, Expansion J w u := by
  classical
  induction J using Finset.strongInductionOn generalizing w with
  | _ J ih =>
    have hs (a : ℝ) (ha : a ∈ J) : Sparse (jump a w) a := by
      have he : steps (J.erase a) (jump a w) = 0 := by
        rw [steps_comm,← split_steps ha,hk]
      have hr := hJ.mono (Finset.erase_subset a J)
      obtain ⟨g,hg⟩ := ih (J.erase a) (Finset.erase_ssubset ha) hr (hw.jump a) he
      refine hg.sparse hr (hJ.1 _ ha).ne' ?_
      intro b hb h
      obtain ⟨hn,hb'⟩ := Finset.mem_erase.mp hb
      exact hn (hJ.2 _ ha _ hb' h).symm
    choose! u hu using fun a ha => (hs a ha).settle
    exact ⟨u,assemble_values hJ hk fun a ha =>
      ⟨hu a ha,(hu a ha).tame (hJ.1 _ ha) hw (hs a ha)⟩⟩

end PlanarTiling.LineMass
