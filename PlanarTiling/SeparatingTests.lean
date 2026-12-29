import PlanarTiling.MovingPairing

/-! Separation of individual vectors suffices to test errors of
every order, even if there is no distinguished finite list of tests. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Asymptotics Filter Topology Flat
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Region} {v w : ℕ → Plane} {f : Scalar} {δ θ p q : SeqR}
    {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → V} {u : ℕ → V}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y : A}

theorem record_vector (hu : Ctrl 1 u) (z : Q δ →ₗ[ℂ] ℂ) :
    ∃ a : V, ∀ f : V →ₗ[ℂ] ℂ, z (record δ u f) = f a := by
  apply inductionCtrl (P := fun u => ∃ a : V, ∀ f : V →ₗ[ℂ] ℂ, z (record δ u f) = f a) hu
  · intro b a _
    refine ⟨z (classOf δ b) • a,fun f => ?_⟩
    have h : record δ (fun n => b n • a) f = f a • classOf δ b := by
      rw [← map_smul]
      apply congrArg (classOf δ)
      ext1 n
      simp only [Pi.smul_apply,map_smul,smul_eq_mul,mul_comm]
    rw [h,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  · refine ⟨0,fun f => ?_⟩
    have h : record δ (0 : ℕ → V) f = 0 := by
      change classOf δ (fun _ => f 0) = 0
      simp only [map_zero]; exact map_zero _
    rw [h,map_zero,map_zero]
  · rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,fun f => ?_⟩
    have h : record δ (u+v) f = record δ u f + record δ v f := by
      change classOf δ (fun n => f (u n + v n)) = _
      simp only [map_add]
      exact map_add (classOf δ) (fun n => f (u n)) (fun n => f (v n))
    rw [h,map_add,ha,hb,map_add]
  rintro b u ⟨a,ha⟩
  refine ⟨b • a,fun f => ?_⟩
  have h : record δ (b • u) f = b • record δ u f := by
    change classOf δ (fun n => f (b • u n)) = _
    simp only [map_smul]
    exact map_smul (classOf δ) b (fun n => f (u n))
  rw [h,map_smul,ha,map_smul]

theorem flat_by_separation (hu : Ctrl 1 u)
    (hs : ∀ a : V, a ≠ 0 → ∃ f : V →ₗ[ℂ] ℂ, f a ≠ 0 ∧ record δ u f = 0) :
    FlatAt δ u := by
  apply flat_test hu
  intro g
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro z
  obtain ⟨a,ha⟩ := record_vector hu z
  change z (record δ u g) = 0
  rw [ha]
  by_cases hn : a = 0
  · rw [hn,map_zero]
  obtain ⟨f,hf,h⟩ := hs a hn
  exact (hf (by rw [← ha,h,map_zero])).elim

variable {M : Model U V}

def Compatible (M : Model U V) (X Y : A) (g : V →ₗ[ℂ] A) :=
  ∀ b a, g (M.op b a) = Form X Y b * g a

structure Probes (M : Model U V) (X Y : A) : Prop where
  detects : Detects X Y
  separates : ∀ a : V, a ≠ 0 → ∃ g : V →ₗ[ℂ] A, Compatible M X Y g ∧ g a ≠ 0

theorem Compatible.jet {g : V →ₗ[ℂ] A} (hg : Compatible M X Y g) (m : ℕ) (b : Plane) (a : V) :
    g (M.jet m b a) = g a * part m (Form X Y b) := by
  have e (k : ℕ) : g ((M.op b ^ k) a) = g a * Form X Y b ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,hg,ih,pow_succ]
      ring
  simp only [Model.jet,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    e,part,term,Finset.mul_sum,mul_smul_comm]

end PlanarTiling.Distribution
