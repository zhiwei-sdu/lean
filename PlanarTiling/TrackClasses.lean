import PlanarTiling.TrackCovers

/-! Displacement classes are defined by eventual equality. We use
the sign for which a site a moves to a minus the error, so that
the translated colour is evaluated at x plus the error. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

def error (m : X → ↥A → Plane) (n : X) (a : ↥A) := a.val - m n a

def motions (l : Filter X) (m : X → ↥A → Plane) : Setoid ↥A where
  r a b := ∀ᶠ n in l, error m n a = error m n b
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ he => he.symm,
    fun h g => (h.and g).mono fun _ he => he.1.trans he.2⟩

abbrev Colors (l : Filter X) (m : X → ↥A → Plane) := Quotient (motions l m)

def color (l : Filter X) (m : X → ↥A → Plane) (a : ↥A) : Colors l m :=
  Quotient.mk (motions l m) a

def step (l : Filter X) (m : X → ↥A → Plane) (n : X) (k : Colors l m) :=
  error m n k.out

def Clean (l : Filter X) (m : X → ↥A → Plane) : Prop :=
  ∀ a b, (∀ᶠ n in l, error m n a = error m n b) ∨ (∀ᶠ n in l, error m n a ≠ error m n b)

theorem clean_ultra (u : Ultrafilter X) (m : X → ↥A → Plane) :
    Clean (u : Filter X) m := by
  intro a b
  exact Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => Classical.em _)

theorem color_eq {a b : ↥A} :
    color l m a = color l m b ↔ ∀ᶠ n in l, error m n a = error m n b :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem step_color (l : Filter X) (m : X → ↥A → Plane) (a : ↥A) :
    ∀ᶠ n in l, step l m n (color l m a) = error m n a :=
  color_eq.mp (Quotient.out_eq (color l m a))

theorem step_small (H : Tracks l A B m) (k : Colors l m) :
    Tendsto (fun n => step l m n k) l (𝓝 0) := by
  simpa only [step,error,sub_self] using tendsto_const_nhds.sub (H.near k.out)
    (a := k.out.val)

theorem Clean.distinct (he : Clean l m) (i j : Colors l m) (hne : i ≠ j) :
    ∀ᶠ n in l, step l m n i ≠ step l m n j := by
  rcases he i.out j.out with h|h
  · exact (hne (i.out_eq.symm.trans ((color_eq.mpr h).trans j.out_eq))).elim
  exact h

end PlanarTiling.Sites
