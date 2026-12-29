import PlanarTiling.Complexity
import PlanarTiling.Recombine

/-! Localization of a compactly supported function against a signed
configuration. An owner is selected by a linear order on the finite list
of relevant differences. The weights themselves may have either sign. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function
open scoped Pointwise

structure Window (F M : Config) where
  E : Finset Plane
  L : Plane →+ ℝ
  zero_mem : 0 ∈ E
  cuts : ∀ {a b x}, M a ≠ 0 → M b ≠ 0 → F (x-a) ≠ 0 → F (x-b) ≠ 0 → b-a ∈ E
  distinct : InjOn L (E : Region)

variable {F M : Config}

theorem make_window (hb : Bornology.IsBounded (support F)) (hl : FLC (support M)) :
    Nonempty (Window F M) := by
  classical
  have he := hl _ (hb.sub hb)
  let E := insert (0:Plane) he.toFinset
  obtain ⟨L,_,hL⟩ := projection E
  refine ⟨⟨E,L,Finset.mem_insert_self _ _,?_,hL⟩⟩
  intro a b x ha hb' hx hy
  apply Finset.mem_insert_of_mem
  apply he.mem_toFinset.mpr
  exact ⟨sub_mem_sub hb' ha,⟨x-a,hx,x-b,hy,by abel⟩⟩

namespace Window
variable (W : Window F M)

def hit (F M : Config) (x b : Plane) : Prop := M b ≠ 0 ∧ F (x-b) ≠ 0

def owns (x a : Plane) : Prop :=
  hit F M x a ∧ ∀ b, hit F M x b → W.L a ≤ W.L b

open Classical in
def patch (a : Plane) : Finset Plane := W.E.filter (fun e => M (a+e) ≠ 0)

def cellOf (p : Finset Plane) (x : Plane) : Prop :=
  0 ∈ p ∧ F x ≠ 0 ∧ ∀ e ∈ p, F (x-e) ≠ 0 → 0 ≤ W.L e

open Classical in
def part (q : Finset Plane × Plane) (y : Plane) : ℤ :=
  if W.cellOf q.1 y then F (y-q.2) else 0

theorem cell_iff (x a : Plane) :
    W.cellOf (W.patch a) (x-a) ↔ W.owns x a := by
  have e : (0 : Plane) ∈ W.patch a ↔ M a ≠ 0 := by simp [patch,W.zero_mem]
  unfold cellOf owns
  rw [e]
  constructor
  · rintro ⟨ha,hx,h⟩
    refine ⟨⟨ha,hx⟩,?_⟩
    rintro b ⟨hb,hy⟩
    have hb' : b-a ∈ W.patch a :=
      Finset.mem_filter.mpr ⟨W.cuts ha hb hx hy,by rwa [add_sub_cancel]⟩
    have := h _ hb' (by rwa [show x-a-(b-a) = x-b by abel])
    rwa [map_sub,sub_nonneg] at this
  · rintro ⟨⟨ha,hx⟩,h⟩
    refine ⟨ha,hx,?_⟩
    intro b hb hy
    have hf : hit F M x (a+b) := ⟨(Finset.mem_filter.mp hb).2,by rwa [sub_add_eq_sub_sub]⟩
    simpa only [map_add,le_add_iff_nonneg_right] using h _ hf

include W in
theorem hit_finite (x b : Plane) (h : hit F M x b) : {a | hit F M x a}.Finite := by
  apply (W.E.finite_toSet.image (fun e => e+b)).subset
  rintro a ⟨ha,hx⟩
  exact ⟨a-b,W.cuts h.1 ha h.2 hx,sub_add_cancel a b⟩

theorem owner (x b : Plane) (h : hit F M x b) : ∃! a, W.owns x a := by
  classical
  have hf := W.hit_finite x b h
  have ne : hf.toFinset.Nonempty := ⟨b,hf.mem_toFinset.mpr h⟩
  obtain ⟨a,ha,hmin⟩ := hf.toFinset.exists_min_image W.L ne
  have ho : W.owns x a :=
    ⟨hf.mem_toFinset.mp ha,fun c hc => hmin c (hf.mem_toFinset.mpr hc)⟩
  refine ⟨a,ho,?_⟩
  intro c hc
  have he : W.L c = W.L a := le_antisymm (hc.2 a ho.1) (ho.2 c hc.1)
  apply sub_eq_zero.mp
  exact W.distinct (W.cuts ho.1.1 hc.1.1 ho.1.2 hc.1.2) W.zero_mem
    (by rw [map_sub,he,sub_self,map_zero])

theorem patch_in (a e : Plane) (he : e ∈ W.E) :
    (W.patch a,e) ∈ W.E.powerset ×ˢ W.E :=
  Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),he⟩

end Window
end PlanarTiling.Shift
