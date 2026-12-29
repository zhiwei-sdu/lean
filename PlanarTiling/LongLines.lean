import PlanarTiling.CrossFlat

/-! A point of essential variation continues along the whole line.
The direction is locally fixed on that line and cannot change at
a limiting point. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

def Edge (F : K → Config) (d : Plane) : Set Plane :=
  {p | ¬ Flat p F ∧ Straight p d F}

def Directed (F : K → Config) : Prop := ∀ p, ∃ d ≠ 0, Straight p d F

theorem edge_closed [Countable K] (hm : ∀ k, Measurable (F k))
    (h : Directed F) (hd : d ≠ 0) : IsClosed (Edge F d) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro p hp
  by_cases hf : Flat p F
  · filter_upwards [hf.eventually] with q hq he
    exact he.1 hq
  obtain ⟨e,he,hs⟩ := h p
  have hn : det e d ≠ 0 := fun hz => hp ⟨hf,hs.parallel he hd hz⟩
  filter_upwards [hs.eventually] with q hq hq'
  exact hq'.1 (cross_flat hm hq hq'.2 hn)

theorem slide_line (p d : Plane) (t : ℝ) :
    Tendsto (fun s : ℝ => (s-t) • d) (𝓝 t) (𝓝 (0:Plane)) ∧
    Tendsto (fun s : ℝ => p + s • d) (𝓝 t) (𝓝 (p+t • d)) := by
  constructor
  · simpa using ((continuous_id'.sub (continuous_const (y := t))).smul
      (continuous_const (y := d)) |>.tendsto t)
  · exact (continuous_const.add (continuous_id'.smul continuous_const)).tendsto _

theorem whole_line [Countable K] (hm : ∀ k, Measurable (F k))
    (h : Directed F) (hd : d ≠ 0) (hp : p ∈ Edge F d) (a : ℝ) :
    p+a • d ∈ Edge F d := by
  let S := (fun t : ℝ => p+t • d) ⁻¹' Edge F d
  have hc : IsClosed S := (edge_closed hm h hd).preimage
    (continuous_const.add (continuous_id'.smul continuous_const))
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    change ¬ Flat (p+t • d) F ∧ Straight (p+t • d) d F at ht
    obtain ⟨h₁,h₂⟩ := slide_line p d t
    filter_upwards [h₁.eventually (ht.2.propagate ht.1),h₂.eventually ht.2.eventually]
      with s hs hs'
    have hn := hs (by rw [det_smul,det_self,mul_zero])
    exact ⟨by simpa only [sub_smul,show (p+t • d)+(s • d-t • d) = p+s • d by abel] using hn,hs'⟩
  have hall := IsClopen.eq_univ (s := S) ⟨hc,ho⟩
    ⟨0,by simpa [S] using hp⟩
  exact show a ∈ S from hall.symm ▸ mem_univ a

end PlanarTiling.Ray
