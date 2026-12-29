import PlanarTiling.PhaseShear

/-! A sequence whose highest nonconstant difference has irrational
increment visits every open arc, even if its representatives use both
endpoints of the closed unit interval. -/
noncomputable section
namespace PlanarTiling.Phase
open Function Set
variable {a : T} {f g : Seq} {k : ℕ}

theorem polynomial_hull (ha : addOrderOf a = 0)
    (hf : deriv^[k+1] f = fun _ => a) (hg : deriv^[k+1] g = fun _ => a) :
    g ∈ hull f := by
  induction k generalizing f g with
  | zero =>
    change deriv f = fun _ => a at hf
    change deriv g = fun _ => a at hg
    obtain ⟨c,rfl⟩ := same_deriv (hg.trans hf.symm)
    exact constants_linear ha hf c
  | succ k ih =>
    have h : ∀ t, plus t (deriv f) ∈ hull (deriv f) := by
      intro t
      apply ih (f := deriv f) hf
      rw [iterate_succ_apply,deriv_plus]
      exact hf
    have hr (y : Seq) (hy : y ∈ hull f) : deriv f ∈ hull (deriv y) :=
      ih (hull_equation (k := k+1+1) (f := f) (g := y) hf hy) hf
    obtain ⟨y,hy,he⟩ := hull_lift (ih (f := deriv f) (g := deriv g) hf hg)
    obtain ⟨c,rfl⟩ := same_deriv he.symm
    exact hull_plus (constants_step h hr c) hy

theorem polynomial_dense (ha : addOrderOf a = 0) (hf : deriv^[k+1] f = fun _ => a) :
    DenseRange f := by
  intro z
  have he : deriv^[k+1] (plus (z-f 0) f) = fun _ => a := by
    rw [iterate_succ_apply,deriv_plus]
    exact hf
  have h := polynomial_hull ha hf he
  have hs : hull f ⊆ (fun g : Seq => g 0) ⁻¹' closure (range f) := by
    apply closure_minimal _ (isClosed_closure.preimage (continuous_apply 0))
    rintro _ ⟨m,rfl⟩
    exact subset_closure ⟨0+m,rfl⟩
  have ht := hs h
  simpa only [mem_preimage,plus,add_sub_cancel] using ht

theorem dense_upper {H : ℤ → ℝ} (hd : DenseRange (fun n => frac (H n)))
    (h0 : ∀ n, 0 ≤ H n) {M : ℝ} (hm : ∀ n, H n ≤ M) : 1 ≤ M := by
  by_contra! h
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := M)).image continuous_frac
  have hs : range (fun n => frac (H n)) ⊆ frac '' Icc 0 M := by
    rintro _ ⟨n,rfl⟩
    exact ⟨H n,⟨h0 n,hm n⟩,rfl⟩
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := closure_minimal hs hc.isClosed (hd (frac ((M+1)/2)))
  have hM : 0 ≤ M := (h0 0).trans (hm 0)
  have hh : x = (M+1)/2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
    ⟨hx,by linarith⟩ ⟨by linarith,by linarith⟩).mp he
  linarith

end PlanarTiling.Phase
