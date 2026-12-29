import PlanarTiling.Attainable

/-! At any attainable limit there is one affine line containing
the whole ultrafilter tail. If the line goes through the origin,
the differences are eventually fixed. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Ray
variable {p : Plane} {v : X → Plane}

theorem anchored_motion (ha : Admissible Ω)
    (hv : ∀ᶠ n in (u : Filter X), v n ∈ attainable Ω)
    (hp : Tendsto v (u : Filter X) (𝓝 p)) :
    p ∈ attainable Ω ∧ ∃ d ≠ 0, (∀ᶠ n in (u : Filter X), det d (v n-p) = 0) ∧
      (det d p = 0 → ∀ᶠ n in (u : Filter X), v n = p) := by
  classical
  obtain ⟨S,hS,hs⟩ := eventually_iff_exists_mem.mp hv
  choose! C hc hz hw using show ∀ n ∈ S, ∃ A, Covers Ω A ∧ 0 ∈ A ∧ v n ∈ A from hs
  have h : ∀ᶠ n in (u : Filter X), n ∈ S := hS
  let A := limit (u : Filter X) C
  obtain ⟨hA,m,H⟩ := compact_tilings ha (h.mono hc)
  let a : ↥A := ⟨0,fun _ => 0,h.mono hz,tendsto_const_nhds⟩
  let b : ↥A := ⟨p,v,h.mono hw,hp⟩
  have h₀ := H.unique ha (h.mono hc) a (f := fun _ => 0) (h.mono hz) tendsto_const_nhds
  have h₁ := H.unique ha (h.mono hc) b (h.mono hw) hp
  obtain ⟨d,hd,hi,he⟩ := limiting_displacements H ha (h.mono hc) (clean_ultra u m)
  refine ⟨⟨A,hA,a.property,b.property⟩,d,hd,?_,?_⟩
  · filter_upwards [h₀,h₁,he a b] with n h₀' h₁' hn
    have eq : error m n a-error m n b = v n-p := by
      change (0-m n a)-(p-m n b) = _
      rw [h₀',h₁']
      abel
    rwa [eq] at hn
  intro hdp
  have h₂ : det d (b.val-a.val) = 0 := by change det d (p-0) = 0; rwa [sub_zero]
  have h₃ := color_eq.mp (hi.same ha hA a b h₂)
  filter_upwards [h₀,h₁,h₃] with n h₀' h₁' hn
  change 0 - m n a = p - m n b at hn
  rw [h₀',h₁',sub_self,eq_comm,sub_eq_zero] at hn
  exact hn.symm

end PlanarTiling.Sites
