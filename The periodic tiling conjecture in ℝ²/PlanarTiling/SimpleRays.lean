import PlanarTiling.DeleteParallel

/-! Pass from a list with repetitions to distinct unoriented lines. -/
noncomputable section
namespace PlanarTiling.Shift
open Function MeasureTheory Filter Topology Metric Equiv
variable {I K G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

def SimpleRays (s : Finset I) (u : I → G) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ c : ℝ, c • u j ≠ u i

variable [MeasurableSpace G] {μ : Measure G} {B : ℕ} {p : G} {R : ℝ}

theorem simplify_rays (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    {F : K → G → ℤ} (hb : ∀ k x, (F k x).natAbs ≤ B)
    {s : Finset I} {u : I → G} (hs : s.Nonempty) (hR : 0 < R)
    (h : ∀ k, MixedZero μ p R s u (F k)) :
    ∃ (t : Finset I) (r : ℝ), t.Nonempty ∧ t ⊆ s ∧ 0 < r ∧ SimpleRays t u ∧
      ∀ k, MixedZero μ p r t u (F k) := by
  classical
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    by_cases hz : SimpleRays s u
    · exact ⟨s,R,hs,Finset.Subset.refl _,hR,hz,h⟩
    unfold SimpleRays at hz
    push_neg at hz
    obtain ⟨i,hi,j,hj,hij,c,hc⟩ := hz
    have h₁ : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij,hi⟩
    have h₂ : j ∉ insert i ((s.erase j).erase i) := by
      rw [Finset.insert_erase h₁]
      exact Finset.notMem_erase _ _
    have hh : ∀ k, MixedZero μ p R (insert j (insert i ((s.erase j).erase i))) u (F k) := by
      rwa [Finset.insert_erase h₁,Finset.insert_erase hj]
    obtain ⟨r,hr,hd⟩ := delete_parallel tr hb (Finset.notMem_erase _ _) h₂ hc hR hh
    rw [Finset.insert_erase h₁] at hd
    obtain ⟨t,r',ht,he,hp,hq,hg⟩ := ih (s.erase j) (Finset.erase_ssubset hj) ⟨_,h₁⟩ hr hd
    exact ⟨t,r',ht,he.trans (Finset.erase_subset _ _),hp,hq,hg⟩

variable [Fintype I] [DecidableEq I] [BorelSpace G] [ProperSpace G] [Nontrivial G]
    [IsAddTorsionFree G] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {l : Filter X} [l.NeBot] {h : X → I → G} {F : I → G → ℤ}

theorem simple_local (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hR : 0 < R) (hm : ∀ i, Measurable (F i)) (hb : ∀ i x, (F i x).natAbs ≤ B)
    (hlim : ∀ i, Tendsto (fun n => h n i) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n)) (c : X → ℤ)
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ ball p R → ∑ i, F i (x+h n i) = c n) :
    ∃ (s : Finset (Perm I)) (u : Perm I → G) (r : ℝ), s.Nonempty ∧
      (∀ i, ‖u i‖ = 1) ∧ 0 < r ∧ SimpleRays s u ∧ ∀ i, MixedZero μ p r s u (F i) := by
  obtain ⟨u,hu,hz⟩ := separate_local tr (show R/3+R/3 < R by linarith) hm hb hlim hi c hs
  obtain ⟨s,r,hn,_,hr,hq,hg⟩ := simplify_rays tr hb Finset.univ_nonempty
    (show 0 < R/3 by positivity) hz
  exact ⟨s,u,r,hn,hu,hr,hq,hg⟩

end PlanarTiling.Shift
