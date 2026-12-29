import PlanarTiling.TestShifts

/-! The finite order condition is local in the compact support of
the test. Both real coordinate derivatives are tested at each depth. -/
noncomputable section
namespace PlanarTiling.Distribution
open Set Function Metric Filter Topology
open scoped ContDiff Pointwise
variable {U K H : Region} {v w : Plane} {f g : Plane → ℂ}
variable {T : Dual U} {m : ℕ} {B C : ℝ}

def e₁ : Plane := (1,0)
def e₂ : Plane := (0,1)

def Jet : ℕ → ℝ → Scalar → Prop
  | 0, B, f => ∀ x, ‖f x‖ ≤ B
  | m+1, B, f =>
    (∀ x, ‖f x‖ ≤ B) ∧ Jet m B (partialD e₁ f) ∧ Jet m B (partialD e₂ f)

def Regular {U : Region} (T : Dual U) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (f : Scalar), On K f → ∀ B : ℝ, 0 ≤ B → Jet m B f → ‖pair T f‖ ≤ C * B

theorem Jet.bound (h : Jet m B f) : ∀ x, ‖f x‖ ≤ B := by
  cases m with
  | zero => exact h
  | succ n => exact h.1

theorem Jet.increase (h : Jet m B f) (he : B ≤ C) : Jet m C f := by
  induction m generalizing f with
  | zero => exact fun x => (h.bound x).trans he
  | succ n ih =>
    exact ⟨fun x => (h.bound x).trans he,ih h.2.1,ih h.2.2⟩

theorem Jet.lower (h : Jet (m+1) B f) : Jet m B f := by
  induction m generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,ih h.2.1,ih h.2.2⟩

theorem Jet.truncate {k : ℕ} (h : Jet m B f) (hk : k ≤ m) : Jet k B f := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.lower

theorem pair_scale (T : Dual U) (hf : f ∈ tests U) (a : ℂ) :
    pair T (a • f) = a * pair T f := by
  rw [pair_eq _ ((tests U).smul_mem a hf),pair_eq _ hf]
  exact map_smul T a ⟨f,hf⟩

theorem pair_add (T : Dual U) (hf : f ∈ tests U) (hg : g ∈ tests U) :
    pair T (f+g) = pair T f + pair T g := by
  rw [pair_eq T ((tests U).add_mem hf hg),pair_eq T hf,pair_eq T hg]
  exact map_add T ⟨f,hf⟩ ⟨g,hg⟩

theorem direction_split (f : Scalar) (v : Plane) :
    partialD v f = (v.1:ℂ) • partialD e₁ f + (v.2:ℂ) • partialD e₂ f := by
  funext x
  have eq : v.1 • e₁ + v.2 • e₂ = v := by ext <;> simp [e₁,e₂]
  have he := congrArg (fderiv ℝ f x) eq
  rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul] at he
  exact he.symm

theorem pair_direction (T : Dual U) (hf : f ∈ tests U) (v : Plane) :
    pair T (partialD v f) = (v.1:ℂ) * pair T (partialD e₁ f) +
      (v.2:ℂ) * pair T (partialD e₂ f) := by
  have h (w : Plane) : partialD w f ∈ tests U := derivative_test ⟨f,hf⟩ _
  rw [direction_split f v,pair_add T ((tests U).smul_mem _ (h _))
    ((tests U).smul_mem _ (h _)),pair_scale _ (h _),pair_scale _ (h _)]

theorem Regular.dX (hr : Regular T) : Regular (derivative U e₁ T) := by
  intro K hk hu
  obtain ⟨m,C,hC,h⟩ := hr K hk hu
  refine ⟨m+1,C,hC,fun f hf B hB he => ?_⟩
  rw [pair_deriv T (show f ∈ tests U from ⟨K,hk,hu,hf⟩),norm_neg]
  exact h _ (hf.deriv hk _) _ hB he.2.1

theorem Regular.dY (hr : Regular T) : Regular (derivative U e₂ T) := by
  intro K hk hu
  obtain ⟨m,C,hC,h⟩ := hr K hk hu
  refine ⟨m+1,C,hC,fun f hf B hB he => ?_⟩
  rw [pair_deriv T (show f ∈ tests U from ⟨K,hk,hu,hf⟩),norm_neg]
  exact h _ (hf.deriv hk _) _ hB he.2.2

end PlanarTiling.Distribution
