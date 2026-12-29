import PlanarTiling.RepeatWindow

/-! Uniformly many possible periods on the line. The kernel may
vary from one equation to another, subject only to the common
support bound and essential nonvanishing. -/
noncomputable section
namespace PlanarTiling.LinearWindow
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℝ} {S D : Set ℝ} {a b R t σ δ : ℝ}

theorem period_list (D V : Set ℝ) (hD : LocFinite D) (hV : V.Finite) (R : ℝ) :
    ∃ P : Set ℝ, P.Finite ∧ (∀ t ∈ P, 0 < t) ∧
      ∀ g w : ℝ → ℝ, Kernel g R → range w ⊆ V →
        support w - support w ⊆ D → w ≠ 0 → ∀ c, Constant g w c →
          ∃ t ∈ P, Periodic w t := by
  classical
  let I := D ∩ Icc (-(2*R)) (2*R)
  have hi : I.Finite := hD _ isCompact_Icc.isBounded
  letI := hi.fintype
  letI := hV.fintype
  let N := Fintype.card (↥I → ↥V)
  let r : ℝ := N*(5*R)+2*R
  refine ⟨D ∩ Ioc 0 (2*r),hD _ (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self),
    fun _ ht => ht.2.1,?_⟩
  intro g w hg hv hd hn c h
  have hw : LocFinite (support w) := (show FLC (support w) from hD.mono hd).localfinite
  obtain ⟨f,hf,hs,hb⟩ := uniform_centres hg hw h hn N
  let code := fun (i : Fin (N+1)) (x : ↥I) => (⟨w (x.val+f i),hv (mem_range_self _)⟩ : ↥V)
  obtain ⟨i,j,he,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by rw [Fintype.card_fin]; exact Nat.lt_succ_self N)
  have hq (x : ℝ) (hx : |x| ≤ 2*R) : w (x+f i) = w (x+f j) := by
    by_cases hz : x ∈ D
    · have ht : x ∈ I := ⟨hz,abs_le.mp hx⟩
      exact congrArg Subtype.val (congrFun heq ⟨x,ht⟩)
    have h₀ (k) : w (x+f k) = 0 := by
      by_contra hne
      exact hz (hd ⟨_,hne,_,hs k,add_sub_cancel_right x (f k)⟩)
    rw [h₀,h₀]
  have hp := patch_period hg hw h hq
  have h₁ (k l) (ht : f l < f k) : f k - f l ∈ D ∩ Ioc 0 (2*r) := by
    refine ⟨hd (sub_mem_sub (hs k) (hs l)),sub_pos.mpr ht,?_⟩
    have hk : |f k| ≤ r := hb k
    have hl : |f l| ≤ r := hb l
    linarith [(abs_le.mp hk).2,(abs_le.mp hl).1]
  rcases lt_or_gt_of_ne (hf.ne he) with h'|h'
  · exact ⟨_,h₁ j i h',by simpa only [neg_sub] using hp.neg⟩
  exact ⟨_,h₁ i j h',hp⟩

theorem finite_alphabet_period (hg : Kernel g R) (hf : FLC (support w))
    (hv : (range w).Finite) {c : ℝ} (h : Constant g w c) :
    ∃ t : ℝ, 0 < t ∧ Periodic w t := by
  by_cases hn : w = 0
  · exact ⟨1,one_pos,by rw [hn]; exact fun _ => rfl⟩
  obtain ⟨P,_,hp,he⟩ := period_list _ _ hf hv R
  obtain ⟨t,ht,he'⟩ := he _ _ hg Subset.rfl Subset.rfl hn _ h
  exact ⟨t,hp _ ht,he'⟩

end PlanarTiling.LinearWindow
