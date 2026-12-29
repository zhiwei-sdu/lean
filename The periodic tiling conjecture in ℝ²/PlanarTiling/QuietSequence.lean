import PlanarTiling.SequenceDiff
import PlanarTiling.MeanZeros

/-! If the k-th difference is integral and has arbitrarily long
zero windows, boundedness forces the circle sequence to be constant.
The windows are expressed using a common ultrafilter. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Filter Topology
variable {f : Series} {k : ℕ}

theorem phase_constant_of_hull {g : Phase.Seq} {a : Phase.T}
    (hz : Phase.deriv^[k] g = 0) (hh : (fun _ => a) ∈ Phase.hull g) :
    g = fun _ => g 0 := by
  induction k with
  | zero =>
    change g = 0 at hz
    rw [hz]
    rfl
  | succ k ih =>
    obtain ⟨b,hb⟩ := Phase.top_const hz
    cases k with
    | zero =>
      change g = fun _ => b at hb
      rw [hb]
    | succ k =>
      have hc := Phase.hull_equation hb hh
      have he : Phase.deriv (fun _ => a) = 0 :=
        funext fun _ => sub_self _
      have h0 : Phase.deriv 0 = 0 := funext fun _ => sub_self _
      rw [iterate_succ_apply,he,iterate_fixed h0] at hc
      exact ih (hb.trans hc.symm)

theorem quiet_constant (hb : Bdd f) (hf : phase (drop1^[k] f) = 0)
    (u : Ultrafilter ℤ) (he : ∀ n : ℤ, ∀ᶠ m in (u : Filter ℤ), drop1^[k] f (n+m) = 0) :
    phase f = fun _ => phase f 0 := by
  obtain ⟨C,hC⟩ := hb
  have h (n : ℤ) := compact_limit (isCompact_Icc (a := -C) (b := C)) u
    (fun m => f (n+m)) (Eventually.of_forall fun m => abs_le.mp (hC (n+m)))
  choose g hg ht using h
  have hlim : Tendsto (fun m => fun n => f (n+m)) (u : Filter ℤ) (𝓝 g) :=
    tendsto_pi_nhds.mpr ht
  have hz : drop1^[k] g = 0 := by
    have hq := ((drop_cont.iterate k).tendsto g).comp hlim
    funext n
    have hn := tendsto_pi_nhds.mp hq n
    exact tendsto_nhds_unique hn
      (tendsto_const_nhds.congr' ((he n).mono fun m hm => by
        simp only [comp_apply,← (drop_shift m).iterate_right k f,Pi.zero_apply,hm]))
  have hx := drop_collapse (f := g) ⟨C,fun n => abs_le.mpr (hg n)⟩ hz
  have hy : Tendsto (fun m => Phase.shift m (phase f)) (u : Filter ℤ) (𝓝 (phase g)) :=
    tendsto_pi_nhds.mpr fun n => (Phase.continuous_frac.tendsto _).comp (ht n)
  have hm := (Phase.hull_closed (phase f)).mem_of_tendsto hy
    (Eventually.of_forall fun _ => Phase.hull_shift _ _)
  rw [hx] at hm
  exact phase_constant_of_hull (a := Phase.frac (g 0)) (phase_drop hf) hm

end PlanarTiling.Average
