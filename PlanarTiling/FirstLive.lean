import PlanarTiling.DenseComponents
import PlanarTiling.RowSeries

/-! A short interval at either essential endpoint. The translation
tests may be countably infinite. The predicate itself does not
have to be Borel, since we only pull back null exceptions. -/
noncomputable section
namespace PlanarTiling.LinearWindow
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℝ} {S D : Set ℝ} {a b R t σ δ : ℝ}

theorem first_live {P : ℝ → Prop} (hb : Bornology.IsBounded {x | P x})
    (hp : ∃ᵐ x ∂volume, P x) (σ : ℝ) (hd : 0 < δ) (hc : D.Countable)
    (hg : ∀ d ∈ D, δ ≤ σ*d) :
    ∃ᵐ x ∂volume, P x ∧ ∀ d ∈ D, ¬ P (x-d) := by
  let cut := {t : ℝ | ∃ᵐ x ∂volume, P x ∧ σ*x < t}
  obtain ⟨L,hL⟩ := (isBounded_iff_subset_ball (0:ℝ)).mp
    ((hb.isCompact_closure.image (continuous_const.mul continuous_id' :
      Continuous (fun x : ℝ => σ*x))).isBounded)
  have hb' (x) (hx : P x) : -L < σ*x ∧ σ*x < L := by
    have h := hL (mem_image_of_mem (fun x : ℝ => σ*x)
      (subset_closure (show x ∈ {x | P x} from hx)))
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_lt] using h
  have hn : cut.Nonempty := ⟨L,hp.mono fun x hx => ⟨hx,(hb' x hx).2⟩⟩
  have hl : BddBelow cut := by
    refine ⟨-L,?_⟩
    intro t ht
    obtain ⟨x,hx,hx'⟩ := (show ∃ᵐ x ∂volume, P x ∧ σ*x < t from ht).exists
    exact ((hb' x hx).1.trans hx').le
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_csInf_lt hn (show sInf cut < sInf cut + δ by linarith)
  have he : ∀ᵐ y ∂volume, ¬ (P y ∧ σ*y < z-δ) :=
    not_frequently.mp fun h => (csInf_le hl (show z-δ ∈ cut from h)).not_gt (by linarith)
  letI := hc.to_subtype
  change ∃ᵐ x ∂volume, P x ∧ σ*x < z at hz
  refine (hz.and_eventually (ae_all_iff.mpr fun d : ↥D =>
    (measurePreserving_sub_right volume d.val).quasiMeasurePreserving.ae he)).mono ?_
  rintro x ⟨⟨hx,hx'⟩,h⟩
  refine ⟨hx,fun d hd' hh => h ⟨d,hd'⟩ ⟨hh,?_⟩⟩
  change σ*(x-d) < z-δ
  rw [mul_sub]
  linarith [hg d hd']

theorem oriented (hs : |σ| = 1) (x : ℝ) : |σ*x| = |x| := by rw [abs_mul,hs,one_mul]

theorem scaled_local (hs : |σ| = 1) (h : LocFinite S) :
    LocFinite ((fun x => σ*x) '' S) := by
  intro W hw
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0:ℝ)).mp hw
  apply ((h (ball 0 R) isBounded_ball).image (fun t => σ*t)).subset
  rintro _ ⟨⟨z,hz,rfl⟩,ht⟩
  refine ⟨z,⟨hz,?_⟩,rfl⟩
  simpa only [mem_ball,Real.dist_eq,sub_zero,oriented hs] using hR ht

end PlanarTiling.LinearWindow
