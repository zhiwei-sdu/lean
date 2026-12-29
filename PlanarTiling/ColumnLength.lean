import PlanarTiling.IsolatedColumns
import PlanarTiling.CommonStep

/-! Section length of an isolated column. Every admissible
period is an integral multiple of the same positive length. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

def lengthAt (Ω : Region) (x : ℝ) : ℝ := (Strip.height Ω x).toReal

theorem level_bounded (ha : Admissible Ω) (x : ℝ) : Bornology.IsBounded (levels Ω x) := by
  apply (ha.1.isCompact_closure.image continuous_snd).isBounded.subset
  intro y hy
  exact ⟨(x,y),subset_closure hy,rfl⟩

theorem length_pos (ha : Admissible Ω) (hx : x ∈ foot Ω) : 0 < lengthAt Ω x :=
  ENNReal.toReal_pos hx (level_bounded ha x).measure_lt_top.ne

theorem length_off (hx : x ∉ foot Ω) : lengthAt Ω x = 0 := by
  have he : Strip.height Ω x = 0 := not_not.mp hx
  rw [lengthAt,he,ENNReal.toReal_zero]

theorem Fills.multiple (h : Fills Ω Z) (hm : MeasurableSet Ω) (hl : LocFinite Z)
    (ht : 0 < t) (hp : Repeats Z t) (hn : Z.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ ∀ᵐ x ∂volume, x ∈ foot Ω → m * lengthAt Ω x = t := by
  letI := (baseZ_finite hl t).fintype
  have he := hp.baseZ_range ht
  obtain ⟨z,hz⟩ := hn
  obtain ⟨⟨a,_⟩,_⟩ := he.symm.subset hz
  letI : Nonempty ↥(baseZ Z t) := ⟨a⟩
  refine ⟨Fintype.card ↥(baseZ Z t),Fintype.card_pos,?_⟩
  filter_upwards [h] with x hx hx'
  have eq := congrArg ENNReal.toReal
    ((hx hx').size (level_meas hm x) ht (baseZ_injective Z ht) he)
  rw [ENNReal.toReal_nsmul,ENNReal.toReal_ofReal ht.le,nsmul_eq_mul] at eq
  exact eq

def UniformHeight (Ω : Region) (a : ℝ) : Prop :=
  0 < a ∧ ∀ᵐ x ∂volume, x ∈ foot Ω → lengthAt Ω x = a

theorem levels_nonempty (hb : b ∈ cols A) : (levels A b).Nonempty := by
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := hb
  exact ⟨y,hx⟩

theorem height_uniform (ha : Admissible Ω) (hm : MeasurableSet Ω) (hc : Covers Ω A)
    (hi : Isolated Ω (cols A) b) : ∃ a, UniformHeight Ω a := by
  obtain ⟨_,_,hp,he⟩ := edge_steps ha hm
  obtain ⟨t,ht,hr⟩ := he A hc _ hi _ (singleton_edge b)
  have hp' := hp _ ht
  obtain ⟨n,hn,h⟩ := (isolated_fills hm hc hi).multiple hm (level_flc ha hc b).localfinite
    hp' hr (levels_nonempty hi.mem)
  refine ⟨t/n,by positivity,?_⟩
  filter_upwards [h] with x hx hx'
  exact (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans (hx hx'))

theorem period_ratio (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hh : UniformHeight Ω a) (hc : Covers Ω A) (hi : Isolated Ω (cols A) b)
    (ht : 0 < t) (hr : Repeats (levels A b) t) :
    ∃ n : ℕ, 0 < n ∧ n*a = t := by
  obtain ⟨n,hn,h⟩ := (isolated_fills hm hc hi).multiple hm (level_flc ha hc b).localfinite
    ht hr (levels_nonempty hi.mem)
  obtain ⟨x,hx,he,he'⟩ := ((frequently_ae_iff.mpr (foot_pos hm ha).ne').and_eventually
    (h.and hh.2)).exists
  exact ⟨n,hn,by rw [← he' hx,he hx]⟩

end PlanarTiling.Project
