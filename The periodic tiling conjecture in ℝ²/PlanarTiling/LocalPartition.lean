import PlanarTiling.TwoMove

/-! The local direction conclusion of the appendix for a finite
measurable partition. The identities are level one and arbitrary
measure-zero exceptions are allowed for each member. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function MeasureTheory Topology Shift
variable {K X : Type*} [Fintype K] {l : Filter X} [l.NeBot]
    {p : Plane} {R : ℝ} {F : K → Config} {h : X → K → Plane}

theorem local_partition (hR : 0 < R)
    (hm : ∀ k, Measurable (F k)) (hb : ∀ k, Binary (F k))
    (hp : ∀ᵐ x ∂volume, x ∈ ball p R → Pure (fun k => F k x))
    (hl : ∀ k, Tendsto (fun n => h n k) l (𝓝 0))
    (hi : ∀ᶠ n in l, Injective (h n))
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ ball p R → ∑ k, F k (x+h n k) = 1) :
    ∃ d : Plane, d ≠ 0 ∧ Straight p d F := by
  classical
  have hB (k x) : (F k x).natAbs ≤ 1 := by
    rcases hb k x with h|h <;> rw [h] <;> decide
  obtain ⟨s,u,r,_,hu,hr,hq,hz⟩ := simple_local plane_translate hR hm hB hl hi (fun _ => 1) hs
  obtain ⟨C⟩ := chart_exists hq hu hm hb ⟨R,hR,hp⟩ hr hz
  rcases C.split with ⟨d,hd,he⟩|ht
  · exact ⟨d,hd,he.straight⟩
  · exact ht.direction hR hm hl hi hs

end PlanarTiling.Ray
