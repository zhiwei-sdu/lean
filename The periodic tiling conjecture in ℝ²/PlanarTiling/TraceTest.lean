import PlanarTiling.LocalImages

/-! A single limit test for both the full and projected difference
conditions. The anchor need only be in the support of the operator. -/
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

theorem fixed_of_paired {v : X → Plane} (hv : Tendsto v (u : Filter X) (𝓝 p))
    {m : X → ↥(Sites.limit (u : Filter X) C) → Plane}
    (H : Tracks (u : Filter X) (Sites.limit (u : Filter X) C) C m)
    (ha : Admissible Ω) (hc : ∀ n, Covers Ω (C n))
    (h : MarkLimit (u : Filter X) m g f)
    (hne : ∀ n, v n ∈ support (act P (lamp (tagSet (C n) (g n) k))))
    (hz : ∀ n, (0 : Plane) ∈ support (act P (lamp (tagSet (C n) (g n) k))))
    (hp : Paired P π (u : Filter X) m f k) :
    ∀ᶠ n in (u : Filter X), π (v n) = π p := by
  have h₁ := trace_survives hv H ha hc h hne
  have h₂ := trace_survives (v := fun _ => 0) tendsto_const_nhds H ha hc h hz
  filter_upwards [hp _ _ h₁ h₂] with n hn
  rw [sub_self,map_zero,map_sub,sub_eq_zero] at hn
  exact hn.symm

theorem images_of_traces [Finite K] [Nonempty K] (ha : Admissible Ω) (hc : Covers Ω A)
    {V : Region → (Plane → K) → Prop}
    (hV : ∀ q, V (recenter A q) (fun z => f (z+q)))
    (h : ∀ {Y : Type} (u : Ultrafilter Y) (C : Y → Region) (g : Y → Plane → K),
      (∀ n, Covers Ω (C n)) → (∀ n, V (C n) (g n)) →
      ∀ (m : Y → ↥(Sites.limit (u : Filter Y) C) → Plane) (f' : Plane → K),
      Tracks (u : Filter Y) (Sites.limit (u : Filter Y) C) C m →
      MarkLimit (u : Filter Y) m g f' → Paired P π (u : Filter Y) m f' k) :
    LocalImages π (support (act P (lamp (tagSet A f k)))) := by
  apply local_of_fixed
  intro Y u v p hv hd
  choose q hq using fun n => anchor_support (hd n)
  let C := fun n => recenter A (q n)
  let g := fun n z => f (z+q n)
  have hc' : ∀ n, Covers Ω (C n) := fun n => hc.recenter _
  obtain ⟨m,H⟩ := limit_tracks (u := u) ha (Eventually.of_forall hc')
  obtain ⟨f',hf⟩ := mark_limit u m g
  exact fixed_of_paired hv H ha hc' hf (fun n => (hq n).1) (fun n => (hq n).2)
    (h u C g hc' (fun n => hV (q n)) m f' H hf)

end PlanarTiling.Project
