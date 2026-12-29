import PlanarTiling.GeneratedDistributions
import PlanarTiling.CoordinateModel

/-! Appendix A, separation of arbitrary small translations. The
quantifiers allow thresholds depending on compact windows, all finite
index sets, and completely unrelated rates of convergence of the shifts. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Coordinates
variable {U : Region} {b : Plane} {T : Dual U}
    {I : Type} [Fintype I] {F : I → Dual U} {h : ℕ → I → Plane}
attribute [local instance] actionModule action_tower
open ScalarAction

theorem image_vanishes {W : Type} [AddCommGroup W] [Module R W] [IsNoetherian R W]
    (ι : W →ₗ[R] Dual U) (hi : Injective ι) (hr : ∀ a, Regular (ι a))
    (hp : Pure R W) (ha : Active allowed W (1:R)) (ho : IsOpen U) (hs : Shrink h)
    (hd : ∀ n, Injective (h n)) {G : I → W} (he : LocalZero (fun i => ι (G i)) h) :
    ∀ i, G i = 0 := by
  letI : Module ℂ W := Module.compHom W (algebraMap ℂ R)
  letI : IsScalarTower ℂ R W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact pure_zero ι hi hr hp ha ho hs hd he

theorem best_zero {W : Type} [AddCommGroup W] [Module R W] [IsNoetherian R W]
    (p : W →ₗ[R] Dual U) (hp : Injective p) (hr : ∀ a, Regular (p a))
    (a : I → W) {q : R} (hq : Best allowed W q)
    (ho : IsOpen U) (hs : Shrink h) (hd : ∀ n, Injective (h n))
    (he : LocalZero (fun i => p (a i)) h) : ∀ i, q • p (a i) = 0 := by
  let t := ScalarAction.times W q
  let N := LinearMap.range t
  let ι : N →ₗ[R] Dual U := p.comp N.subtype
  let G : I → N := fun i => t.rangeRestrict (a i)
  have hi : Injective ι := hp.comp N.subtype_injective
  have ht : ∀ b, Regular (ι b) := fun b => hr b.val
  have hG (i : I) : ι (G i) = q • p (a i) := by
    change p (q • a i) = _
    rw [map_smul]
  have he' : LocalZero (fun i => ι (G i)) h := by
    simp_rw [hG]
    exact he.polynomial ho hs q
  have hN : IsNoetherian R N := isNoetherian_of_surjective W t.rangeRestrict t.range_rangeRestrict
  have hpur : ScalarAction.Pure R N := hq.pure
  have hact : Active allowed N (1:R) := hq.survives
  have onN := @image_vanishes U I _ h ↥N N.addCommGroup N.module hN
  have hz := onN ι hi ht hpur hact ho hs hd (G := G) he'
  intro i
  rw [← hG,hz,map_zero]

theorem image_zero (ho : IsOpen U) (hr : ∀ i, Regular (F i)) (hs : Shrink h)
    (hd : ∀ n, Injective (h n)) (he : LocalZero F h)
    {q : R} (hq : Best allowed (generated F) q) : ∀ i, q • F i = 0 := by
  let M := generated F
  have onM := @best_zero U I _ h ↥M M.addCommGroup M.module (generated_noetherian F)
  have reg : ∀ a, Regular (M.subtype a) := generated_regular (F := F) hr
  have hh := onM M.subtype M.subtype_injective reg (original F) (q := q) hq ho hs hd
  exact hh he

/-- Lemma A.1. A common product of real directional first-order
factors annihilates the entire family. -/
theorem lemmaA1 (ho : IsOpen U) (hr : ∀ i, Regular (F i)) (hs : Shrink h)
    (hd : ∀ n, Injective (h n)) (he : LocalZero F h) : Separated F := by
  by_contra hn
  haveI := generated_noetherian F
  obtain ⟨q,hq⟩ := choose_best (active_if_unseparated hn)
  obtain ⟨i,hi⟩ := active_nonzero hq.1
  exact hi (image_zero ho hr hs hd he hq i)

end PlanarTiling.Distribution
