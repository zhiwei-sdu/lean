import PlanarTiling.WindowGlue
import PlanarTiling.Patches

/-! Neighbourhoods modulo null sets, with two distinct limiting
letter vectors at any point of essential variation. -/
noncomputable section
namespace PlanarTiling.Shift
open Filter Set Function Topology Metric MeasureTheory

theorem nearAE_iff {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} {p : G} {P : G → Prop} :
    NearAE μ p P ↔ ∀ᶠ x in 𝓝 p ⊓ ae μ, P x := by
  rw [eventually_inf]
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨ball p r,ball_mem_nhds _ hr,{x | x ∈ ball p r → P x},h,fun _ hx => hx.2 hx.1⟩
  · rintro ⟨s,hs,t,ht,he⟩
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨r,hr,?_⟩
    filter_upwards [ht] with x hx hy
    exact he _ ⟨hsub hy,hx⟩

theorem constantNear_iff {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} {p : G} {f : G → ℤ} :
    ConstantNear μ p f ↔ ∃ c, ∀ᶠ x in 𝓝 p ⊓ ae μ, f x = c := by
  simp only [← nearAE_iff,NearAE,ConstantNear,ConstantOn]
  exact ⟨fun ⟨r,hr,c,h⟩ => ⟨c,r,hr,h⟩,fun ⟨c,r,hr,h⟩ => ⟨r,hr,c,h⟩⟩

theorem two_letters {X K : Type*} [Finite K] {Z : X → K → ℤ} {l : Filter X}
    {B : ℕ} (hb : ∀ x k, (Z x k).natAbs ≤ B)
    (h : ∀ c, ¬∀ᶠ x in l, Z x = c) :
    ∃ (a b : K → ℤ) (u v : Ultrafilter X), a ≠ b ∧
      (u : Filter X) ≤ l ∧ (v : Filter X) ≤ l ∧
      (∀ᶠ x in (u : Filter X), Z x = a) ∧ (∀ᶠ x in (v : Filter X), Z x = b) := by
  have hl (c) : (l ⊓ 𝓟 {x | Z x ≠ c}).NeBot :=
    frequently_iff_neBot.mp (not_eventually.mp (h c))
  have stabilise (u : Ultrafilter X) : ∃ a, ∀ᶠ x in (u : Filter X), Z x = a := by
    have hex k : ∃ z, ∀ᶠ x in (u : Filter X), Z x k = z := by
      refine eventually_constant (finite_Icc (-(B:ℤ)) (B:ℤ)) u (fun x => Z x k) ?_
      intro x
      change Z x k ∈ Icc (-(B:ℤ)) (B:ℤ)
      rw [mem_Icc]
      have := hb x k
      omega
    choose a ha using hex
    exact ⟨a,(eventually_all.mpr ha).mono (fun _ he => funext he)⟩
  letI := hl 0
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {x | Z x ≠ 0})
  obtain ⟨a,ha⟩ := stabilise u
  letI := hl a
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {x | Z x ≠ a})
  obtain ⟨b,hb'⟩ := stabilise v
  have he : ∀ᶠ x in (v : Filter X), Z x ≠ a := le_principal_iff.mp (hv.trans inf_le_right)
  obtain ⟨x,hx,hy⟩ := (he.and hb').exists
  exact ⟨a,b,u,v,fun e => hx (hy.trans e.symm),hu.trans inf_le_left,hv.trans inf_le_left,ha,hb'⟩

end PlanarTiling.Shift
