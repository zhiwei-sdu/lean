import PlanarTiling.Plane
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Infinite-order rotations of the circle and compact limits. -/
noncomputable section
namespace PlanarTiling
open Set Filter Function Topology

def tailU : Ultrafilter ℕ := Ultrafilter.of atTop

theorem tailU_le : (tailU : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

theorem compact_limit {X I : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (u : Ultrafilter I) (f : I → X)
    (hf : ∀ᶠ n in (u : Filter I), f n ∈ K) :
    ∃ x ∈ K, Tendsto f (u : Filter I) (𝓝 x) := by
  have h : (u.map f : Filter X) ≤ 𝓟 K := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hf
  obtain ⟨x,hx,he⟩ := hk.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at he
  exact ⟨x,hx,he⟩

theorem tail_limit {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : ℕ → X) :
    ∃ x, Tendsto f (tailU : Filter ℕ) (𝓝 x) := by
  obtain ⟨x,_,h⟩ := compact_limit isCompact_univ tailU f (Eventually.of_forall fun _ => mem_univ _)
  exact ⟨x,h⟩

namespace Phase
abbrev T := AddCircle (1:ℝ)
def frac : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples 1)

theorem continuous_frac : Continuous frac := AddCircle.continuous_mk' _

theorem onto (t : T) : ∃ x : ℝ, frac x = t := QuotientAddGroup.mk_surjective t

theorem frac_one : frac 1 = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨1,one_zsmul _⟩

theorem frac_int (n : ℤ) : frac n = 0 := by
  rw [← mul_one (n:ℝ),← zsmul_eq_mul,map_zsmul,frac_one,smul_zero]

theorem rotation {a : T} (ha : addOrderOf a = 0) : DenseRange (fun n : ℤ => n • a) := by
  let H := (AddSubgroup.zmultiples a).comap frac
  have hd : Dense (H : Set ℝ) := by
    rcases AddSubgroup.dense_or_cyclic H with he|⟨c,hc⟩
    · exact he
    rw [← AddSubgroup.zmultiples_eq_closure] at hc
    have h1 : (1:ℝ) ∈ H := by
      change frac 1 ∈ AddSubgroup.zmultiples a
      rw [frac_one]
      exact zero_mem _
    obtain ⟨x,hx⟩ := onto a
    have h2 : x ∈ H := by
      change frac x ∈ AddSubgroup.zmultiples a
      rw [hx]
      exact AddSubgroup.mem_zmultiples a
    rw [hc,AddSubgroup.mem_zmultiples_iff] at h1 h2
    obtain ⟨m,hm⟩ := h1
    obtain ⟨n,hn⟩ := h2
    have h0 : m • a = 0 := by
      rw [← hx,← map_zsmul,← hn,smul_comm,hm,map_zsmul,frac_one,smul_zero]
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero,ha] at h0
    simp only [Nat.cast_zero,zero_dvd_iff] at h0
    rw [h0,zero_smul] at hm
    exact (zero_ne_one hm).elim
  rw [DenseRange,← AddSubgroup.coe_zmultiples,← QuotientAddGroup.dense_preimage_mk]
  exact hd

end Phase
end PlanarTiling
