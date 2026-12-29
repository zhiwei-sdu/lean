import PlanarTiling.ProjectedFamily
import PlanarTiling.Patches

/-! An auxiliary colouring of the centres. Its values off the
centres do not matter. Closed balls ensure compactness of witnesses. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}

open scoped Pointwise
variable {D : Set ℝ} {X : Type} {C : X → Region} {u : Ultrafilter X} {l : Filter X}
  {m : X → ↥A → Plane} {f : Plane → K} {g : X → Plane → K}

def Marked (Ω A : Region) (R : ℝ) (f : Plane → K) : Prop :=
  Coherent Ω (fun a : ↥A => f a.val) ∧
    ∀ (k : K) (p : Plane), ∃ a ∈ A, f a = k ∧ a ∈ closedBall p R

def MarkLimit (l : Filter X) (m : X → ↥A → Plane) (g : X → Plane → K) (f : Plane → K) :=
  ∀ a : ↥A, ∀ᶠ n in l, g n (m n a) = f a.val

theorem mark_limit [Finite K] [Nonempty K] (u : Ultrafilter X)
    (m : X → ↥A → Plane) (g : X → Plane → K) :
    ∃ f, MarkLimit (u : Filter X) m g f := by
  classical
  choose h hh using fun a : ↥A => Shift.eventually_constant (finite_univ (α := K)) u
    (fun n => g n (m n a)) (fun _ => mem_univ _)
  exact ⟨fun x => if hx : x ∈ A then h ⟨x,hx⟩ else Classical.arbitrary K,
    fun a => by simpa only [dif_pos a.property] using hh a⟩

theorem track_difference (H : Tracks l A C m) (hl : LocFinite D)
    (hs : ∀ n, cols (C n) - cols (C n) ⊆ D) (a b : ↥A) :
    ∀ᶠ n in l, (m n a).1 - (m n b).1 = a.val.1 - b.val.1 := by
  apply eventually_fixed hl (((continuous_fst.tendsto a.val).comp (H.near a)).sub
    ((continuous_fst.tendsto b.val).comp (H.near b)))
  filter_upwards [H.mem a,H.mem b] with n h₁ h₂
  exact hs n (sub_mem_sub ⟨_,h₁,rfl⟩ ⟨_,h₂,rfl⟩)

theorem limit_differences [l.NeBot] (H : Tracks l A C m) (hl : LocFinite D)
    (hs : ∀ n, cols (C n) - cols (C n) ⊆ D) : cols A - cols A ⊆ D := by
  rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
  let a : ↥A := ⟨p,hp⟩
  let b : ↥A := ⟨q,hq⟩
  obtain ⟨n,⟨h₁,h₂⟩,he⟩ := ((H.mem a |>.and (H.mem b)).and
    (track_difference H hl hs a b)).exists
  change a.val.1 - b.val.1 ∈ D
  rw [← he]
  exact hs n (sub_mem_sub ⟨_,h₁,rfl⟩ ⟨_,h₂,rfl⟩)

theorem Touch.of_sub_eq (h : Touch Ω a b) (he : x-y = a-b) : Touch Ω x y := by
  have ht := h.shift (y-b)
  rwa [show a+(y-b) = x by linarith,show b+(y-b) = y by ring] at ht

theorem MarkLimit.coherent [l.NeBot] (h : MarkLimit l m g f)
    (H : Tracks l A C m) (hl : LocFinite D) (hs : ∀ n, cols (C n) - cols (C n) ⊆ D)
    (hg : ∀ n, Marked Ω (C n) R (g n)) : Coherent Ω (fun a : ↥A => f a.val) := by
  intro a b ht
  obtain ⟨n,⟨⟨h₁,h₂⟩,hd⟩,h₃,h₄⟩ := (((H.mem a |>.and (H.mem b)).and
    (track_difference H hl hs a b)).and ((h a).and (h b))).exists
  exact h₃.symm.trans (((hg n).1 ⟨_,h₁⟩ ⟨_,h₂⟩ (ht.of_sub_eq hd)).trans h₄)

end PlanarTiling.Project
