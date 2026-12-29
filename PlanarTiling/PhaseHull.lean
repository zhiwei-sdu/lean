import PlanarTiling.PhaseCircle

/-! The shift orbit closure on the compact space of circle-valued
sequences. Taking a first difference commutes with forming the hull. -/
noncomputable section
namespace PlanarTiling.Phase
open Function Set Filter Topology
abbrev Seq := ℤ → T
def shift (m : ℤ) (f : Seq) : Seq := fun n => f (n+m)
def plus (c : T) (f : Seq) : Seq := fun n => f n + c
def deriv (f : Seq) : Seq := fun n => f (n+1) - f n
def hull (f : Seq) : Set Seq := closure (range fun m => shift m f)

variable {f g : Seq} {a b : T} {k : ℕ}

theorem shift_cont (m : ℤ) : Continuous (shift m) :=
  continuous_pi fun n => continuous_apply (n+m)
theorem plus_cont (c : T) : Continuous (plus c) :=
  continuous_pi fun n => (continuous_apply n).add continuous_const
theorem deriv_cont : Continuous deriv :=
  continuous_pi fun n => (continuous_apply (n+1)).sub (continuous_apply n)

theorem shift_deriv (m : ℤ) : Semiconj (shift m) deriv deriv := by
  intro f
  funext n
  simp only [deriv,shift,add_right_comm n m]

theorem deriv_plus (a : T) (f : Seq) : deriv (plus a f) = deriv f := by
  funext n
  simp only [deriv,plus,add_sub_add_right_eq_sub]

theorem same_deriv (he : deriv g = deriv f) : ∃ c, g = plus c f := by
  have hp : Periodic (g-f) 1 := by
    intro n
    have e := congrFun he n
    change g (n+1) - g n = f (n+1) - f n at e
    simp only [Pi.sub_apply]
    rw [sub_eq_iff_eq_add.mp e]
    abel
  refine ⟨(g-f) 0,?_⟩
  funext n
  have hh := hp.zsmul_eq n
  rw [zsmul_eq_mul,mul_one,Int.cast_id,Pi.sub_apply] at hh
  rw [plus,← hh]
  abel

theorem hull_closed (f : Seq) : IsClosed (hull f) := isClosed_closure
theorem hull_shift (f : Seq) (m : ℤ) : shift m f ∈ hull f := subset_closure ⟨m,rfl⟩
theorem hull_self (f : Seq) : f ∈ hull f := by
  have he : shift 0 f = f := funext fun n => by rw [shift,add_zero]
  simpa only [he] using hull_shift f 0

theorem hull_map {p : Seq → Seq} (hp : Continuous p)
    (he : ∀ m, p (shift m f) ∈ hull g) {h : Seq} (hh : h ∈ hull f) :
    p h ∈ hull g := by
  have hs : hull f ⊆ p ⁻¹' hull g := by
    apply closure_minimal _ ((hull_closed g).preimage hp)
    rintro _ ⟨m,rfl⟩
    exact he m
  exact hs hh

theorem hull_move (hg : g ∈ hull f) (m : ℤ) : shift m g ∈ hull f := by
  apply hull_map (shift_cont m) _ hg
  intro l
  have he : shift m (shift l f) = shift (m+l) f := funext fun n => by simp only [shift,add_assoc]
  exact he.symm ▸ hull_shift f (m+l)

theorem hull_sub (hg : g ∈ hull f) : hull g ⊆ hull f := by
  apply closure_minimal _ (hull_closed f)
  rintro _ ⟨m,rfl⟩
  exact hull_move hg m

theorem hull_plus (hh : plus a g ∈ hull f) {y : Seq} (hy : y ∈ hull g) :
    plus a y ∈ hull f :=
  hull_map (plus_cont a) (fun m => hull_move hh m) hy

theorem hull_lift (hg : g ∈ hull (deriv f)) : ∃ y ∈ hull f, deriv y = g := by
  have hc := ((hull_closed f).isCompact.image deriv_cont).isClosed
  have hs : hull (deriv f) ⊆ deriv '' hull f := by
    apply closure_minimal _ hc
    rintro _ ⟨m,rfl⟩
    exact ⟨_,hull_shift f m,(shift_deriv m f).symm⟩
  exact hs hg

theorem hull_equation (he : deriv^[k] f = fun _ => a) (hg : g ∈ hull f) :
    deriv^[k] g = fun _ => a := by
  have hs : hull f ⊆ {y | deriv^[k] y = fun _ => a} := by
    apply closure_minimal _ (isClosed_eq (deriv_cont.iterate k) continuous_const)
    rintro _ ⟨m,rfl⟩
    change deriv^[k] (shift m f) = _
    rw [← (shift_deriv m).iterate_right k f,he]
    rfl
  exact hs hg

end PlanarTiling.Phase
