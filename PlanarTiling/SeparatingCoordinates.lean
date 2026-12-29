import PlanarTiling.ProjectSubmodule

/-! Torsion-free coordinates over a quotient domain, constructed
without changing scalars on the source or choosing a fraction field. -/
noncomputable section
namespace PlanarTiling.ScalarAction
open Function
variable {R B V W : Type} [CommRing R] [CommRing B] [Algebra R B] [IsDomain B]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

def Reflects (R B V : Type) [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup V] [Module R V] : Prop :=
  ∀ (r : R) (x : V), r • x = 0 ↔ algebraMap R B r = 0 ∨ x = 0

theorem visible_start (h : Reflects R B V) {v : V} (hv : v ≠ 0) :
    ∃ U : Submodule R V, Visible B v U := by
  let p := LinearMap.toSpanSingleton R V v
  let g := Algebra.linearMap R B
  have hk : LinearMap.ker p ≤ LinearMap.ker g := fun r hr =>
    ((h r v).mp hr).resolve_right hv
  have hp : p 1 = v := one_smul _ _
  have hm : v ∈ LinearMap.range p := ⟨1,hp⟩
  refine ⟨LinearMap.range p,descent p g hk,hm,?_⟩
  have he : (⟨v,hm⟩ : LinearMap.range p) = p.rangeRestrict 1 := Subtype.ext hp.symm
  rw [he]
  have e := descent_eq p g hk 1 (LinearMap.mem_range_self _ _)
  change descent p g hk (p.rangeRestrict 1) = algebraMap R B 1 at e
  rw [e,map_one]
  exact one_ne_zero

theorem visible_mul (h : Reflects R B V) {U : Submodule R V} {v y : V}
    (hf : Visible B v U) (hy : y ∉ U) {r : R} (hr : r • y ∈ U) (hne : r • y ≠ 0) :
    ∃ K : Submodule R V, U < K ∧ Visible B v K := by
  obtain ⟨f,hv,hf⟩ := hf
  let m : V →ₗ[R] V := r • LinearMap.id
  let K := U.comap m
  have hm : U ≤ K := fun a ha => U.smul_mem r ha
  let t : K →ₗ[R] U := (m.comp K.subtype).codRestrict U fun a => a.property
  have he : t ⟨v,hm hv⟩ = r • (⟨v,hv⟩ : U) := rfl
  refine ⟨K,⟨hm,fun h' => hy (h' hr)⟩,f.comp t,hm hv,?_⟩
  rw [LinearMap.comp_apply,he,map_smul,Algebra.smul_def]
  exact mul_ne_zero (fun e => hne ((h r y).mpr (.inl e))) hf

theorem separate [IsNoetherian R V] (h : Reflects R B V) {v : V} (hv : v ≠ 0) :
    ∃ f : V →ₗ[R] B, f v ≠ 0 := by
  obtain ⟨U,hU⟩ := visible_start h hv
  revert hU
  induction U using IsNoetherian.induction with
  | hgt U ih =>
    intro hu
    by_cases hall : ∀ y, y ∈ U
    · obtain ⟨f,_,hf⟩ := hu
      exact ⟨f.comp (LinearMap.id.codRestrict U hall),hf⟩
    obtain ⟨y,hy⟩ := not_forall.mp hall
    by_cases he : ∀ r : R, r • y ∈ U → r • y = 0
    · obtain ⟨K,hk,h⟩ := visible_larger hu hy he
      exact ih K hk h
    push_neg at he
    obtain ⟨r,hr,hne⟩ := he
    obtain ⟨K,hk,h⟩ := visible_mul h hu hy hr hne
    exact ih K hk h

end PlanarTiling.ScalarAction
