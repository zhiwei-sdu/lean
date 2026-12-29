import PlanarTiling.Sampling

/-! Sample one row from each residue by a half-open strip rule.
The shift is constant on a row, so the change sums to zero there,
and therefore on every finite incidence constraint. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Shift

def pick (u d : Plane) (f : Weight) : Weight :=
  fun x => f (x + (-⌊areaMap u x / areaMap u d⌋) • d)

variable {u d : Plane} {C : Board} {f : Weight}

theorem pick_across (hd : areaMap u d ≠ 0) (f : Weight) : Periodic (pick u d f) d := by
  intro x
  unfold pick
  rw [map_add,add_div,div_self hd,Int.floor_add_one,neg_add,add_zsmul,neg_one_smul]
  congr 1
  abel

theorem pick_along (hp : Periodic f u) (d : Plane) : Periodic (pick u d f) u := by
  intro x
  rw [pick,map_add,area_self,add_zero,add_right_comm,hp _]
  rfl

theorem Board.RowStable.pick_eq (h : C.RowStable u d f) (hd : d ∈ C.allowed) (x : Plane) :
    ∑ a ∈ C.sites x, pick u d f a = ∑ a ∈ C.sites x, f a := by
  have hh (a : Plane) (ha : a ∈ C.sites x) :
      areaMap u a ∈ (C.sites x).image (areaMap u) := Finset.mem_image_of_mem _ ha
  rw [← Finset.sum_fiberwise_of_maps_to hh,← Finset.sum_fiberwise_of_maps_to hh f]
  apply Finset.sum_congr rfl
  intro t _
  have he := h.period hd x t C.allowed.zero_mem (-⌊t / areaMap u d⌋)
  simp only [add_zero] at he
  apply Eq.trans _ he
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [pick,(Finset.mem_filter.mp ha).2]

theorem pick_supported (hd : d ∈ C.allowed) (hs : support f ⊆ C.E) (u : Plane) :
    support (pick u d f) ⊆ C.E :=
  fun x hx => (hd.1.int_mul (-⌊areaMap u x / areaMap u d⌋) x).mpr (hs hx)

def filled (s : Finset Plane) (v : Plane → Plane) (d : Plane)
    (b : Weight) (H : Plane → Weight) : Weight :=
  fun x => b x + ∑ i ∈ s, (pick (v i) d (H i) x - H i x)

namespace Filling
variable {s : Finset Plane} {v : Plane → Plane} {b : Weight} {H : Plane → Weight}
    (F : Filling C s v d b H)
include F

theorem filled_binary (h : ∀ i ∈ s, Follows d b (H i)) (x : Plane) :
    Bit (filled s v d b H x) :=
  F.bit_sample h x (fun i => -⌊areaMap (v i) x / areaMap (v i) d⌋)

theorem filled_sites : support (filled s v d b H) ⊆ C.E := by
  intro x hx
  by_contra hn
  have h0 (f : Weight) (hs : support f ⊆ C.E) : f x = 0 :=
    notMem_support.mp fun h => hn (hs h)
  apply hx
  rw [filled,h0 b F.sites,zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  rw [h0 _ (pick_supported F.permit (F.grid i hi) _),h0 _ (F.grid i hi),sub_self]

theorem filled_sum (x : Plane) :
    ∑ a ∈ C.sites x, filled s v d b H a = (C.G x : ℝ) := by
  have he := F.meets x 0 C.allowed.zero_mem
  simp only [add_zero] at he
  unfold filled
  rw [Finset.sum_add_distrib,he,Finset.sum_comm]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i hi => ?_)
  rw [Finset.sum_sub_distrib,(F.rows i hi).pick_eq F.permit,sub_self]

theorem filled_period {e : Plane} (he : Shared s v e)
    (hm : ∀ i ∈ s, e ∈ lattice (v i) d) : Periodic (filled s v d b H) e := by
  intro x
  have hp (i : Plane) (hi : i ∈ s) : pick (v i) d (H i) (x+e) = pick (v i) d (H i) x :=
    period_span (pick_along (F.along i hi) d) (pick_across (F.transverse i hi) _) (hm i hi) x
  have hh := F.variation e he x
  rw [Finset.sum_sub_distrib] at hh
  simp only [filled,Finset.sum_sub_distrib]
  rw [Finset.sum_congr (s₁ := s) rfl hp]
  linarith

end Filling
end PlanarTiling.Average
