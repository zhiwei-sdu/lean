import PlanarTiling.MatchingTraces

/-! The projected differences here are restricted by a planar
bound before applying the projection. With the identity map this
is exactly finite local complexity. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise
variable {D : Set ℝ} {X : Type} {C : X → Region} {u : Ultrafilter X} {l : Filter X}
  {m : X → ↥A → Plane} {f : Plane → K} {g : X → Plane → K}
variable {n : ℕ} {w : Plane → Fin n}
open Shift
variable {k : K} {r s : X → Plane} {P : Pol}
variable {e : Change} {t : ℝ}
variable {G : Type} [AddCommGroup G] {π : Plane →+ G}

def LocalImages (π : Plane →+ G) (A : Region) : Prop :=
  ∀ W : Region, Bornology.IsBounded W → (π '' ((A-A) ∩ W)).Finite

def Paired (P : Pol) (π : Plane →+ G) (l : Filter X) (m : X → ↥A → Plane)
    (f : Plane → K) (k : K) : Prop :=
  ∀ r s : X → Plane, act P (lamp (traceSet l m r f k)) ≠ 0 →
    act P (lamp (traceSet l m s f k)) ≠ 0 → ∀ᶠ n in l, π (r n) = π (s n)

theorem LocalImages.flc (h : LocalImages (AddMonoidHom.id Plane) A) : FLC A := by
  intro W hw
  simpa only [AddMonoidHom.coe_id,image_id] using h W hw

theorem local_of_fixed (h : ∀ {Y : Type} (u : Ultrafilter Y) (v : Y → Plane) (p : Plane),
    Tendsto v (u : Filter Y) (𝓝 p) → (∀ n, v n ∈ A-A) →
    ∀ᶠ n in (u : Filter Y), π (v n) = π p) : LocalImages π A := by
  intro W hw
  have hh : ∃ s : Finset G, ∀ v ∈ (A-A) ∩ W, ∃ z ∈ s, π v = z := by
    apply Sites.finite_tests
    intro u v hv
    obtain ⟨p,_,hp⟩ := compact_limit hw.isCompact_closure u v
      (Eventually.of_forall fun n => subset_closure (hv n).2)
    exact ⟨_,h u v p hp (fun n => (hv n).1)⟩
  obtain ⟨s,hs⟩ := hh
  apply s.finite_toSet.subset
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨z,hz,he⟩ := hs _ hv
  exact he.symm ▸ hz

theorem lamp_recenter (A : Region) (q : Plane) (f : Plane → K) (k : K) :
    lamp (tagSet (recenter A q) (fun z => f (z+q)) k) = move (lamp (tagSet A f k)) q := by
  funext p
  have he : p ∈ recenter A q ↔ p+q ∈ A := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [sub_add_cancel]
    exact fun hx => ⟨_,hx,add_sub_cancel_right _ _⟩
  simp only [move,lamp,tagSet,mem_setOf_eq]
  split_ifs <;> simp_all

theorem anchor_support (hv : d ∈ support (act P (lamp (tagSet A f k))) -
    support (act P (lamp (tagSet A f k)))) :
    ∃ q, let M := act P (lamp (tagSet (recenter A q) (fun z => f (z+q)) k))
         d ∈ support M ∧ (0 : Plane) ∈ support M := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hv
  refine ⟨b,?_⟩
  simp only [lamp_recenter,mem_support,move_act,sub_add_cancel,zero_add]
  exact ⟨ha,hb⟩

end PlanarTiling.Project
