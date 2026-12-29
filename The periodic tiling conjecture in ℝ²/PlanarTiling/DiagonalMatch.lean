import PlanarTiling.VagueMatching

/-! Countably many equality decisions for the errors, on one
strictly increasing subsequence. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}

theorem thin_tracks {Y : Type*} {s : Filter Y} {σ : Y → X}
    (H : Tracks l A C m) (h : Tendsto σ s l) :
    Tracks s A (C ∘ σ) (m ∘ σ) :=
  ⟨fun a => h.eventually (H.mem a),fun a => (H.near a).comp h,
    fun W hw => h.eventually (H.exhaust W hw)⟩

theorem clean_sequence (hA : A.Countable) (m : ℕ → ↥A → Plane) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Clean atTop (m ∘ σ) := by
  classical
  letI := hA.to_subtype
  let f : ℕ → ↥A × ↥A → Bool := fun n p => decide (error m n p.1 = error m n p.2)
  obtain ⟨g,_,σ,hσ,h⟩ := isCompact_univ.tendsto_subseq (x := f) (fun n => mem_univ _)
  refine ⟨σ,hσ,fun a b => ?_⟩
  have he := (tendsto_pi_nhds.mp h (a,b)).eventually
    ((isOpen_discrete {g (a,b)}).eventually_mem (mem_singleton _))
  by_cases h' : g (a,b) = false
  · right
    filter_upwards [he] with n hn
    have hn' : f (σ n) (a,b) = false := Eq.trans hn h'
    simpa [f,error] using hn'
  have h' : g (a,b) = true := by cases h0 : g (a,b) <;> simp_all only [not_true_eq_false]
  left
  filter_upwards [he] with n hn
  have hn' : f (σ n) (a,b) = true := Eq.trans hn h'
  simpa [f,error] using hn'

theorem match_and_thin {D : ℕ → Region} (ha : Admissible Ω) (hA : Covers Ω A)
    (hc : ∀ n, Covers Ω (D n))
    (ht : Tendsto (fun i => count (D i)) atTop (𝓝 (count A))) :
    ∃ (m : ℕ → ↥A → Plane) (σ : ℕ → ℕ), Tracks atTop A D m ∧ StrictMono σ ∧
      Tracks atTop A (D ∘ σ) (m ∘ σ) ∧ Clean atTop (m ∘ σ) := by
  obtain ⟨m,H⟩ := matches_of_vague ha hA (Eventually.of_forall hc) ht
  obtain ⟨σ,hσ,h⟩ := clean_sequence hA.1 m
  exact ⟨m,σ,H,hσ,thin_tracks H hσ.tendsto_atTop,h⟩

end PlanarTiling.Vague
