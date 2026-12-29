import PlanarTiling.SeparateMarks
import PlanarTiling.CopiesOfFactors

/-! Reading a fixed finite polynomial on a moving observation
window selects exactly the limit sites with the observation's
displacement and label. -/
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

def tagSet (A : Region) (f : Plane → K) (k : K) : Region := {z ∈ A | f z = k}

def traceSet (l : Filter X) (m : X → ↥A → Plane) (r : X → Plane)
    (f : Plane → K) (k : K) : Region :=
  {z | ∃ hz : z ∈ A, f z = k ∧ ∀ᶠ n in l, error m n ⟨z,hz⟩ = r n}

theorem trace_mem (a : ↥A) :
    a.val ∈ traceSet l m r f k ↔ f a.val = k ∧ ∀ᶠ n in l, error m n a = r n :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨a.property,h⟩⟩

theorem trace_step (hr : Tendsto r (u : Filter X) (𝓝 0))
    {m : X → ↥(Sites.limit (u : Filter X) C) → Plane}
    (H : Tracks (u : Filter X) (Sites.limit (u : Filter X) C) C m)
    (ha : Admissible Ω) (hc : ∀ n, Covers Ω (C n))
    (h : MarkLimit (u : Filter X) m g f) (z : Plane) (k : K) :
    ∀ᶠ n in (u : Filter X), lamp (tagSet (C n) (g n) k) (z-r n) =
      lamp (traceSet (u : Filter X) m r f k) z := by
  let l : Filter X := u
  by_cases hz : z ∈ traceSet l m r f k
  · obtain ⟨hz',hk,he⟩ := hz
    let a : ↥(Sites.limit l C) := ⟨z,hz'⟩
    filter_upwards [he,H.mem a,h a] with n hn h₁ h₂
    have h₃ : z-r n = m n a := by
      change z-m n a = r n at hn
      rw [← hn,sub_sub_cancel]
    rw [lamp_on (show z ∈ traceSet l m r f k from ⟨hz',hk,he⟩),h₃]
    exact lamp_on (show m n a ∈ tagSet (C n) (g n) k from ⟨h₁,h₂.trans hk⟩)
  have hs : ∀ᶠ n in (u : Filter X), z-r n ∉ tagSet (C n) (g n) k := by
    by_contra hn
    have ht := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
    simp only [not_not] at ht
    have hmem := ht.mono fun _ hx => hx.1
    have he : Tendsto (fun n => z-r n) l (𝓝 z) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := z)).sub hr
    have hx : z ∈ Sites.limit l C := ⟨_,hmem,he⟩
    let a : ↥(Sites.limit l C) := ⟨z,hx⟩
    have hu := H.unique ha (Eventually.of_forall hc) a hmem he
    obtain ⟨n,⟨h₁,h₂⟩,h₃⟩ := ((hu.and (h a)).and ht).exists
    rw [h₁] at h₂
    apply hz
    refine ⟨hx,h₂.symm.trans h₃.2,?_⟩
    filter_upwards [hu] with n hn
    change z-m n a = r n
    rw [hn,sub_sub_cancel]
  filter_upwards [hs] with n hn
  exact (lamp_off hn).trans (lamp_off hz).symm

end PlanarTiling.Project
