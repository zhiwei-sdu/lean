import PlanarTiling.SmallSystem

/-! Choose the rows far enough apart in scale. At each extension only
finitely many previous sums have to be protected. The index filter
can be arbitrary and no rates of approach are prescribed. -/
noncomputable section
namespace PlanarTiling.Shift
open Filter Function Topology Equiv
variable {X I G : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup G]
    {l : Filter X} [l.NeBot] {h : X → I → G} {P : X → Prop}

theorem separate_rowsums (hlim : ∀ i, Tendsto (fun n => h n i) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n)) (hp : ∀ᶠ n in l, P n) (s : Finset I) :
    ∃ r : I → X, (∀ i, P (r i)) ∧ ∀ a b : I → I,
      ∑ i ∈ s, h (r i) (a i) = ∑ i ∈ s, h (r i) (b i) → ∀ i ∈ s, a i = b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨n,hn⟩ := hp.exists
    exact ⟨fun _ => n,fun _ => hn,by simp⟩
  | insert k s hk ih =>
    obtain ⟨r,hr,he⟩ := ih
    let S := fun a : I → I => ∑ i ∈ s, h (r i) (a i)
    have hs : ∀ᶠ n in l, ∀ a b : I → I,
        h n (a k)+S a = h n (b k)+S b → S a = S b := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases hab : S a = S b
      · exact Eventually.of_forall fun _ _ => hab
      have hl : Tendsto (fun n => h n (a k) - h n (b k)) l (𝓝 0) := by
        simpa only [sub_zero] using (hlim (a k)).sub (hlim (b k))
      filter_upwards [hl.eventually_ne (show 0 ≠ S b-S a from
        Ne.symm (sub_ne_zero.mpr (Ne.symm hab)))] with n hn heq
      exact (hn (by rw [sub_eq_sub_iff_add_eq_add,add_comm (S b)]; exact heq)).elim
    obtain ⟨n,hp',hi',hn⟩ := (hp.and (hi.and hs)).exists
    refine ⟨update r k n,?_,?_⟩
    · intro i
      by_cases h : i = k
      · rw [h,update_self]; exact hp'
      · rw [update_of_ne h]
        exact hr i
    · have eq (a : I → I) :
          ∑ i ∈ insert k s, h (update r k n i) (a i) = h n (a k) + S a := by
        rw [Finset.sum_insert hk,update_self]
        congr 1
        apply Finset.sum_congr rfl
        intro i hmem
        rw [update_of_ne (show i ≠ k from fun e => hk (e ▸ hmem))]
      intro a b heq i hmem
      rw [eq,eq] at heq
      have hS := hn a b heq
      rcases Finset.mem_insert.mp hmem with rfl|hmem'
      · rw [hS] at heq
        exact hi' (add_right_cancel heq)
      · exact he _ _ hS i hmem'

omit [DecidableEq I] in
theorem permSum_rows (v : I → I → G) (σ : Perm I) :
    permSum v σ = ∑ i, v i (σ.symm i) := by
  simpa only [permSum,Equiv.symm_apply_apply] using
    Equiv.sum_comp σ (fun i => v i (σ.symm i))

theorem late_matrix (hlim : ∀ i, Tendsto (fun n => h n i) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n)) (hp : ∀ᶠ n in l, P n) :
    ∃ r : I → X, (∀ i, P (r i)) ∧ Injective (permSum (fun i => h (r i))) := by
  obtain ⟨r,hr,he⟩ := separate_rowsums hlim hi hp Finset.univ
  refine ⟨r,hr,?_⟩
  intro σ τ hst
  rw [permSum_rows,permSum_rows] at hst
  exact Equiv.symm_bijective.injective (Perm.ext (fun i => he _ _ hst i (Finset.mem_univ i)))

end PlanarTiling.Shift
