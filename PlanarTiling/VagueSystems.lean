import PlanarTiling.VagueLimit

/-! Lemma 11.1 with compactness in the topology of continuous
compactly supported tests, including systems carrying finite labels. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}
open Project
variable {F : Set Region} {t : ℝ}

theorem compact_covers (ha : Admissible Ω) :
    IsCompact (count '' {A | Covers Ω A}) := by
  classical
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro u hu
  have h : ∀ᶠ z in (u : Filter Data), ∃ A, Covers Ω A ∧ count A = z :=
    le_principal_iff.mp hu
  let C : Data → Region := fun z =>
    if hz : ∃ A, Covers Ω A ∧ count A = z then Classical.choose hz else ∅
  have he : ∀ᶠ z in (u : Filter Data), Covers Ω (C z) ∧ count (C z) = z := by
    filter_upwards [h] with z hz
    simpa only [C,dif_pos hz] using Classical.choose_spec hz
  have hc := he.mono (fun _ hz => hz.1)
  refine ⟨_,mem_image_of_mem count (show Sites.limit (u : Filter Data) C ∈
    {A | Covers Ω A} from (compact_tilings ha hc).1),?_⟩
  simpa only [Tendsto,map_id] using (show Tendsto id (u : Filter Data)
    (𝓝 (count (Sites.limit (u : Filter Data) C))) from
      (count_limit ha hc).congr' (he.mono fun _ hz => hz.2))

theorem lemma111 (ha : Admissible Ω) (ht : 0 < t) (hn : F.Nonempty)
    (hc : ∀ A ∈ F, Covers Ω A) (hk : IsCompact (count '' F))
    (hF : GridMoves F t) (hs : ∀ A ∈ F, Shift.finiteAbscissae A t) :
    ∃ B ∈ F, ∃ n : ℕ, 0 < n ∧ Repeats (Project.cols B) (n*t) :=
  grid_system_period ha ht hn hc (count_closed ha hc hk) hF hs

theorem lemma111_parameter [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (ha : Admissible Ω) (ht : 0 < t) (hc : ∀ x, Covers Ω (C x))
    (hk : Continuous (count ∘ C)) (hF : GridMoves (range C) t)
    (hs : ∀ x, Shift.finiteAbscissae (C x) t) :
    ∃ x, ∃ n : ℕ, 0 < n ∧ Repeats (Project.cols (C x)) (n*t) := by
  have h := isCompact_range hk
  rw [range_comp] at h
  obtain ⟨_,⟨x,rfl⟩,he⟩ := lemma111 ha ht (range_nonempty C)
    (by rintro _ ⟨x,rfl⟩; exact hc x) h hF (by rintro _ ⟨x,rfl⟩; exact hs x)
  exact ⟨x,he⟩

theorem read_finite_sum {K : Type*} [Fintype K] (f : K → Config)
    (hl : ∀ i, LocFinite (support (f i))) : read (∑ i, f i) = ∑ i, read (f i) := by
  classical
  funext φ
  have hf : (⋃ i, support (f i) ∩ support φ.val).Finite :=
    finite_iUnion fun i => hl i _ (Test.bounded φ)
  let s := hf.toFinset
  have hs (i) : support (fun z => (f i z : ℝ) * φ.val z) ⊆ (↑s : Region) := by
    intro p hp
    have hne : f i p ≠ 0 := fun h => left_ne_zero_of_mul hp (by rw [h,Int.cast_zero])
    exact hf.mem_toFinset.mpr (mem_iUnion.mpr ⟨i,hne,right_ne_zero_of_mul hp⟩)
  have hu : support (fun z => ((∑ i, f i) z : ℝ) * φ.val z) ⊆ (↑s : Region) := by
    intro p hp
    by_contra h
    apply hp
    simp only [Finset.sum_apply,Int.cast_sum,Finset.sum_mul]
    exact Finset.sum_eq_zero (fun i _ => by_contra fun hn => h (hs i hn))
  rw [read,finsum_eq_sum_of_support_subset _ hu,Finset.sum_apply]
  simp only [Finset.sum_apply,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ (hs i)).symm

theorem lemma111_colored [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {K : Type} [Fintype K] (c : X → Plane → K)
    (ha : Admissible Ω) (ht : 0 < t) (hc : ∀ x, Covers Ω (C x))
    (hk : ∀ k, Continuous (fun x => count (tagSet (C x) (c x) k)))
    (hF : GridMoves (range C) t) (hs : ∀ x, Shift.finiteAbscissae (C x) t) :
    ∃ x, ∃ n : ℕ, 0 < n ∧ Repeats (Project.cols (C x)) (n*t) := by
  have he : count ∘ C = fun x => ∑ k, count (tagSet (C x) (c x) k) := by
    funext x
    change read (lamp (C x)) = _
    rw [← sum_tags (C x) (c x)]
    apply read_finite_sum
    intro i
    rw [lamp_support]
    exact ((hc x).locFinite ha).mono (fun _ h => h.1)
  exact lemma111_parameter ha ht hc (by rw [he]; exact continuous_finset_sum _ fun i _ => hk i)
    hF hs

end PlanarTiling.Vague
