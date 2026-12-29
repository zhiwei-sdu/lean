import PlanarTiling.PencilRecords

/-! Both alternatives for the pencil force all coefficient functionals
to vanish modulo flat sequences. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {E B : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]
    {u : ℕ → E} {P R W : E →ₗ[ℂ] B}
variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem Relation.invariant (h : Relation δ a b u P R W) (ha : Tiny a) (hb : Tiny b)
    (hp : Injective P) {z : ℂ} (hz : R = z • P) :
    Pencil.Stable (mult δ ha + z • mult δ hb) (LinearMap.range (record δ u)) := by
  rintro _ ⟨f,rfl⟩
  obtain ⟨g,rfl⟩ := extend_form hp f
  have he : g.comp R = z • g.comp P := by
    rw [hz]
    exact LinearMap.ext fun _ => map_smul g _ _
  have hh := h.scalar ha hb g
  rw [he,map_smul,map_smul] at hh
  exact ⟨_,hh.symm⟩

theorem Relation.dependent (hd : Scale δ) (h : Relation δ a b u P R W) (ha : Tiny a)
    (hb : Tiny b) (hp : Injective P) {z : ℂ} (hz : R = z • P)
    (ho : δ =O[L] (a + z • b)) : record δ u = 0 := by
  have hh := h.invariant ha hb hp hz
  rw [← mult_linear] at hh
  exact LinearMap.range_eq_bot.mp (stable_zero hd (ha.linear hb z) ho hh)

theorem independent (hd : Scale δ) (ha : Tiny a) (hb : Tiny b)
    (ho : δ =O[L] (a + Complex.I • b))
    (hx : ∃ P R W : E →ₗ[ℂ] B, Relation δ a b u P R W ∧ Injective P)
    (hy : ∀ z : ℂ, ∃ P R W : E →ₗ[ℂ] B, Relation δ a b u P R W ∧ Injective (R + z • P)) :
    record δ u = 0 := by
  obtain ⟨P,R,W,h,hp⟩ := hx
  have he (z : ℂ) (f : E →ₗ[ℂ] ℂ) : ∃ g, mult δ hb (record δ u f) -
      (mult δ ha (record δ u g) - z • mult δ hb (record δ u g)) ∈
      LinearMap.range (record δ u) := by
    obtain ⟨_,_,_,hg,hi⟩ := hy z
    exact hg.second ha hb z hi f
  obtain ⟨M,hM,hl,hX,hY⟩ := Pencil.finite_closure (mult_commute δ ha hb)
    (h.first ha hb hp) he
  have hs := hX.addScale hY Complex.I
  rw [← mult_linear] at hs
  rw [stable_zero hd (ha.linear hb Complex.I) ho hs] at hl
  exact LinearMap.range_eq_bot.mp (bot_unique hl)

end PlanarTiling.Flat
