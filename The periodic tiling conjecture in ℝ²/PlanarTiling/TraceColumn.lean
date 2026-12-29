import PlanarTiling.TraceOperator

/-! A nonvanishing trace must see a nonisolated column whenever
the vertical period difference divides its operator. -/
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

def WholeColumns (A B : Region) : Prop :=
  B ⊆ A ∧ ∀ a b : ↥A, a.val.1 = b.val.1 → a.val ∈ B → b.val ∈ B

theorem WholeColumns.period (h : WholeColumns A B) (ht : ColumnPeriod Ω t)
    (hc : Covers Ω A) (hi : ∀ a : ↥A, a.val ∈ B → Isolated Ω (cols A) a.val.1) :
    Period B (0,t) := by
  rintro ⟨x,y⟩
  rw [show ((x,y):Plane)+(0,t) = (x,y+t) by ext <;> simp]
  constructor
  · intro hx
    have ha := h.1 hx
    have hb : (x,y+t) ∈ A := (ht.2 _ hc x (hi ⟨_,ha⟩ hx) y).mp ha
    exact h.2 ⟨_,ha⟩ ⟨_,hb⟩ rfl hx
  intro hx
  have hb := h.1 hx
  have ha : (x,y) ∈ A := (ht.2 _ hc x (hi ⟨_,hb⟩ hx) y).mpr hb
  exact h.2 ⟨_,hb⟩ ⟨_,ha⟩ rfl hx

theorem changed_period (h : Period (e '' B) (0,t)) : Period B (e.symm (0,t)) := by
  intro z
  have he := h (e z)
  rw [Change.image,mem_preimage,mem_preimage,map_add,e.symm_apply_apply] at he
  exact he

theorem trace_witness (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hc : Covers Ω A) (ht : ColumnPeriod (e '' Ω) t)
    (hd : delta (e.symm (0,t)) ∣ P)
    (hf : Coherent (e '' Ω) (fun a : ↥(e '' A) => f (e.symm a.val)))
    (hg : Coherent (e '' Ω) (color l m ∘ pullSite e A))
    (hn : act P (lamp (traceSet l m r f k)) ≠ 0) :
    ∃ a : ↥(e '' A), f (e.symm a.val) = k ∧ ¬Isolated (e '' Ω) (cols (e '' A)) a.val.1 ∧
      ∀ᶠ n in l, error m n (pullSite e A a) = r n := by
  let B := traceSet l m r f k
  have he (a : ↥(e '' A)) : a.val ∈ e '' B ↔ f (e.symm a.val) = k ∧
      ∀ᶠ n in l, error m n (pullSite e A a) = r n := by
    rw [Change.image e B,mem_preimage]
    exact trace_mem (pullSite e A a)
  have hw : WholeColumns (e '' A) (e '' B) := by
    refine ⟨image_mono (fun z hz => ?_),?_⟩
    · obtain ⟨hz',_⟩ := hz
      exact hz'
    intro a b hab hx
    have hu : Touch (e '' Ω) a.val.1 b.val.1 := by
      rw [hab]
      exact touch_refl (measurable_change hm e) (Change.admissible e ha) _
    obtain ⟨h₁,h₂⟩ := (he a).mp hx
    exact (he b).mpr ⟨(hf a b hu).symm.trans h₁,
      ((color_eq.mp (hg a b hu)).and h₂).mono fun _ h => h.1.symm.trans h.2⟩
  by_contra! h
  apply hn
  apply zero_of_period _ hd
  apply changed_period
  apply hw.period ht (Change.covers e hc)
  intro a hx
  obtain ⟨h₁,h₂⟩ := (he a).mp hx
  by_contra hi
  exact h a h₁ hi h₂

end PlanarTiling.Project
