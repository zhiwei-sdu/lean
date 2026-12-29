import PlanarTiling.FlatSpectrum

/-! Test vector-valued coefficients by all scalar linear forms. A
first-order relation on the coefficients induces two pencil identities
on their scalar sequences modulo errors. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {E B : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]
    {u : ℕ → E} {P R W : E →ₗ[ℂ] B}

def record (δ : SeqR) (u : ℕ → E) : (E →ₗ[ℂ] ℂ) →ₗ[ℂ] Q δ where
  toFun f := classOf δ (fun n => f (u n))
  map_add' f g := map_add (classOf δ) (fun n => f (u n)) (fun n => g (u n))
  map_smul' z f := map_smul (classOf δ) z (fun n => f (u n))

def Relation (δ : SeqR) (a b : SeqC) (u : ℕ → E) (P R W : E →ₗ[ℂ] B) :=
  ∀ f : B →ₗ[ℂ] ℂ, classOf δ (fun n => f (W (u n) + a n • P (u n) + b n • R (u n))) = 0

theorem Relation.scalar (h : Relation δ a b u P R W) (ha : Tiny a) (hb : Tiny b)
    (f : B →ₗ[ℂ] ℂ) :
    mult δ ha (record δ u (f.comp P)) + mult δ hb (record δ u (f.comp R)) =
      record δ u (-f.comp W) := by
  have he := h f
  let g := fun n => f (W (u n))
  let p := fun n => f (P (u n))
  let r := fun n => f (R (u n))
  have ht : (fun n => f (W (u n) + a n • P (u n) + b n • R (u n))) = g + a*p + b*r := by
    funext n
    simp only [g,p,r,map_add,map_smul,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
  rw [ht,map_add,map_add,add_assoc] at he
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_right he

theorem extend_form (hp : Injective P) (f : E →ₗ[ℂ] ℂ) :
    ∃ g : B →ₗ[ℂ] ℂ, g.comp P = f := by
  obtain ⟨s,hs⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hp)
  exact ⟨f.comp s,by rw [LinearMap.comp_assoc,hs,LinearMap.comp_id]⟩

theorem Relation.first (h : Relation δ a b u P R W) (ha : Tiny a) (hb : Tiny b)
    (hp : Injective P) (f : E →ₗ[ℂ] ℂ) :
    ∃ g, mult δ ha (record δ u f) - mult δ hb (record δ u g) ∈ LinearMap.range (record δ u) := by
  obtain ⟨g,rfl⟩ := extend_form hp f
  refine ⟨-(g.comp R),-g.comp W,?_⟩
  rw [map_neg (record δ u) (g.comp R),map_neg (mult δ hb),sub_neg_eq_add]
  exact (h.scalar ha hb g).symm

theorem Relation.second (h : Relation δ a b u P R W) (ha : Tiny a) (hb : Tiny b)
    (z : ℂ) (hp : Injective (R + z • P)) (f : E →ₗ[ℂ] ℂ) :
    ∃ g, mult δ hb (record δ u f) -
      (mult δ ha (record δ u g) - z • mult δ hb (record δ u g)) ∈ LinearMap.range (record δ u) := by
  obtain ⟨g,rfl⟩ := extend_form hp f
  refine ⟨-(g.comp P),-g.comp W,?_⟩
  have he : g.comp (R + z • P) = g.comp R + z • g.comp P := by
    ext x
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  rw [he,map_add,map_smul,map_add,map_smul,map_neg (record δ u) (g.comp P),
    map_neg (mult δ ha),map_neg (mult δ hb),smul_neg,← h.scalar ha hb]
  abel

end PlanarTiling.Flat
