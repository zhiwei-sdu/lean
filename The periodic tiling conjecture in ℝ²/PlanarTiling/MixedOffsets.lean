import PlanarTiling.ParameterBox

/-! With two nonparallel directions, any small displacement of the
base point can be absorbed into a small translation of the parameters. -/
noncomputable section
namespace PlanarTiling.Ray
open Function Shift Set
variable {I : Type*} {s T : Finset I} {u : I → Plane}

theorem transverse {i j : I} (hs : SimpleRays s u) (hu : ∀ i, ‖u i‖ = 1)
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) : det (u i) (u j) ≠ 0 := by
  intro h
  obtain ⟨c,hc⟩ := parallel (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) h
  exact hs j hj i hi (Ne.symm hne) c hc

theorem two_parameters {i j : I} (hi : i ∈ T) (hj : j ∈ T)
    (hd : det (u i) (u j) ≠ 0) :
    ∃ g : Plane → I → ℝ, Continuous g ∧ g 0 = 0 ∧ ∀ x, offset u T (g x) = x := by
  classical
  let c := coords (u i) (u j)
  let f := fun x k => if k = i then (c x).1 else 0
  let h := fun x k => if k = j then (c x).2 else 0
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    by_cases he : k = i
    · simp only [f,if_pos he,c,coords]
      exact (continuous_det' _).div_const _
    · simp only [f,if_neg he]
      exact continuous_const
  have hh : Continuous h := by
    apply continuous_pi
    intro k
    by_cases he : k = j
    · simp only [h,if_pos he,c,coords]
      exact (continuous_det _).div_const _
    · simp only [h,if_neg he]
      exact continuous_const
  refine ⟨fun x => f x + h x,hf.add hh,?_,?_⟩
  · funext k
    simp [f,h,c,coords,det]
  · intro x
    rw [offset_add]
    have h₁ : offset u T (f x) = (c x).1 • u i := by
      rw [offset,Finset.sum_eq_single_of_mem i hi]
      · simp [f]
      · intro k _ hk
        simp [f,hk]
    have h₂ : offset u T (h x) = (c x).2 • u j := by
      rw [offset,Finset.sum_eq_single_of_mem j hj]
      · simp [h]
      · intro k _ hk
        simp [h,hk]
    rw [h₁,h₂]
    exact frame_coords hd x

def mixedFaces (s : Finset I) : Finset (Finset I) := s.powerset.filter fun T => 2 ≤ T.card

theorem mixedFaces_iff : T ∈ mixedFaces s ↔ T ⊆ s ∧ 2 ≤ T.card := by
  rw [mixedFaces,Finset.mem_filter,Finset.mem_powerset]

theorem correct_offset (hs : SimpleRays s u) (hu : ∀ i, ‖u i‖ = 1)
    (p : Plane) (hT : T ∈ mixedFaces s) :
    ∃ v : Plane → I → ℝ, Continuous v ∧ v p = 0 ∧
      ∀ x a, p + offset u T (a + v x) = x + offset u T (a - component u p x) := by
  obtain ⟨hsub,hc⟩ := mixedFaces_iff.mp hT
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hc
  obtain ⟨g,hg,hz,he⟩ := two_parameters hi hj (transverse hs hu (hsub hi) (hsub hj) hne)
  refine ⟨fun x => g (x-p) - component u p x,
    (hg.comp (continuous_id.sub continuous_const)).sub (component_cont u p),?_,?_⟩
  · simp only [sub_self,hz,component_self]
  · intro x a
    rw [offset_add,offset_sub,offset_sub,he]
    abel

end PlanarTiling.Ray
