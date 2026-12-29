import PlanarTiling.LocalVertices
import PlanarTiling.Graph

/-! The obstruction to an affine change to rational vertices in Section 2. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}

def RatPoint (a : Plane) : Prop := (∃ r : ℚ, a.1 = r) ∧ (∃ s : ℚ, a.2 = s)

theorem RatPoint.sub {a b : Plane} (ha : RatPoint a) (hb : RatPoint b) : RatPoint (a-b) := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := ha
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hb
  exact ⟨⟨r-u, by simp [hr,hu]⟩,⟨s-v, by simp [hs,hv]⟩⟩

theorem alpha_proportion {r s : ℝ} (hr : ∃ a : ℚ, r = a) (hs : ∃ b : ℚ, s = b)
    (he : ((4*R:ℕ):ℝ) * r = alpha * s) : s = 0 := by
  obtain ⟨a,rfl⟩ := hr
  obtain ⟨b,rfl⟩ := hs
  by_contra hn
  apply alpha_ne_rat (((4*R:ℕ):ℚ)*a/b)
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,eq_div_iff hn,he]

theorem no_affine_rationalization (E : Plane ≃ₗ[ℝ] Plane) (p : Plane) :
    ¬ ∀ a, UpperVertex starTile a → RatPoint (E a + p) := by
  intro h
  let a : Plane := (0,1/(D:ℝ))
  let b : Plane := (alpha,1/(D:ℝ))
  let c : Plane := (((4*R:ℕ):ℝ),1/(D:ℝ))
  have ha : RatPoint (E a + p) := h _ three_vertices.1
  have hb : RatPoint (E b + p) := h _ three_vertices.2.1
  have hc : RatPoint (E c + p) := h _ three_vertices.2.2
  have hba : RatPoint (E (b-a)) := by simpa only [map_sub,add_sub_add_right_eq_sub] using hb.sub ha
  have hca : RatPoint (E (c-a)) := by simpa only [map_sub,add_sub_add_right_eq_sub] using hc.sub ha
  have hratio : ((4*R:ℕ):ℝ) • (b-a) = alpha • (c-a) := by
    ext <;> simp [a,b,c,mul_comm]
  have hmap := congrArg E hratio
  rw [map_smul,map_smul] at hmap
  have hzero : E (c-a) = 0 := Prod.ext
    (alpha_proportion hba.1 hca.1 (congrArg Prod.fst hmap))
    (alpha_proportion hba.2 hca.2 (congrArg Prod.snd hmap))
  have he := congrArg Prod.fst (sub_eq_zero.mp (E.map_eq_zero_iff.mp hzero))
  norm_num [c,a,parameters.1] at he

end PlanarTiling
