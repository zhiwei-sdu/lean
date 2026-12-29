import PlanarTiling.SequenceBound

/-! Bilinear operations multiply the orders of coefficient bounds. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {x y : ℕ → V} {p q : SeqR}

theorem Ctrl.smul (hx : Ctrl p x) (ha : a =O[L] q) :
    Ctrl (q*p) (fun i => a i • x i) := by
  apply inductionCtrl (P := fun y => Ctrl (q*p) (fun i => a i • y i)) hx
  · intro b v hb
    simp only [smul_smul]
    exact single _ (ha.mul hb)
  · simp only [Pi.zero_apply,smul_zero]
    exact null _ _
  · intro y z h k
    simp only [Pi.add_apply,smul_add]
    exact h.add k
  intro z y h
  simp only [Pi.smul_apply,smul_comm _ z]
  exact h.scale z

theorem Ctrl.apply {F : Type} [AddCommGroup F] [Module ℂ F]
    {z : ℕ → W} (hx : Ctrl p x) (hz : Ctrl q z) (f : V →ₗ[ℂ] W →ₗ[ℂ] F) :
    Ctrl (p*q) (fun n => f (x n) (z n)) := by
  apply inductionCtrl (P := fun y => Ctrl (p*q) (fun i => f (y i) (z i))) hx
  · intro b v hb
    simp only [map_smul,LinearMap.smul_apply]
    exact (hz.map (f v)).smul hb
  · simp only [Pi.zero_apply,map_zero,LinearMap.zero_apply]
    exact null _ _
  · intro y u h k
    simp only [Pi.add_apply,map_add,LinearMap.add_apply]
    exact h.add k
  intro a y h
  simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply]
  exact h.scale a

variable {A : Type} [CommRing A] [Algebra ℂ A] {r s : ℕ → A}

theorem Ctrl.mul (hr : Ctrl p r) (hs : Ctrl q s) :
    Ctrl (p*q) (fun n => r n * s n) := hr.apply hs (LinearMap.mul ℂ A)

theorem Ctrl.pow (hr : Ctrl p r) (k : ℕ) : Ctrl (p^k) (fun n => r n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using fixed (1:A)
  | succ k ih => simp only [pow_succ]; exact ih.mul hr

theorem Ctrl.range (hx : Ctrl p x) :
    ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ n, x n ∈ E := by
  apply inductionCtrl (P := fun y =>
    ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ n, y n ∈ E) hx
  · intro a v _
    exact ⟨Submodule.span ℂ {v},inferInstance,fun n =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))⟩
  · exact ⟨⊥,inferInstance,fun _ => rfl⟩
  · rintro y z ⟨E,he,hy⟩ ⟨F,hf,hz⟩
    exact ⟨E ⊔ F,inferInstance,fun n => Submodule.mem_sup.mpr ⟨_,hy n,_,hz n,rfl⟩⟩
  rintro z y ⟨E,he,hy⟩
  exact ⟨E,he,fun n => E.smul_mem z (hy n)⟩

end PlanarTiling.Flat
