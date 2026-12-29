import PlanarTiling.ColorWindow
import PlanarTiling.BorelTile

/-! Limiting displacements for general measurable planar tiles.
The hypothesis Clean is exactly the pairwise tail dichotomy.
The two conclusions permit different exceptional null sets for
different translations and different thresholds for finite tests. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

open Ray Shift
variable {K : Type*} {c : ↥A → K} {d : Plane}

def ParallelPaint (Ω : Region) (c : ↥A → K) (d : Plane) : Prop :=
  ∀ z, det d z = 0 → ∀ᵐ x ∂volume, ∀ k, paint Ω c k x = paint Ω c k (x+z)

theorem ParallelPaint.congr {V : Region} (H : ParallelPaint V c d)
    (he : V =ᶠ[ae volume] Ω) (hA : A.Countable) : ParallelPaint Ω c d := by
  intro z hz
  have h := paint_congr he hA c
  filter_upwards [h,H z hz,(plane_translate (-z)).quasiMeasurePreserving.ae h] with x hx hy ht k
  rw [sub_neg_eq_add] at ht
  exact (hx k).symm.trans ((hy k).trans (ht k))

theorem Tracks.mobile [l.NeBot] (H : Tracks l A B m) (ha : Admissible Ω)
    (hm : MeasurableSet Ω) (hc : ∀ᶠ n in l, Covers Ω (B n)) (he : Clean l m) :
    Mobile (paint Ω (color l m)) (step l m) l := by
  have hs := H.covers ha hc
  exact ⟨paint_meas hm hs.1 _,fun _ => lamp_binary _,paint_pure hs _,
    paint_active ha (fun k => ⟨k.out,k.out_eq⟩),step_small H,he.distinct,
    fun p R _ b => H.color_window ha hc p R b⟩

theorem limiting_displacements [l.NeBot] (H : Tracks l A B m) (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n)) (he : Clean l m) :
    ∃ d ≠ 0, ParallelPaint Ω (color l m) d ∧
      ∀ a b : ↥A, ∀ᶠ n in l, det d (error m n a - error m n b) = 0 := by
  obtain ⟨V,_,hm,hV,hv,hc'⟩ := borel_subtile ha
  have hA := (H.covers ha hc).1
  letI := hA.to_subtype
  have H' := H.mobile hV hm (hc.mono fun _ hn => (hc' _).mpr hn) he
  obtain ⟨d,hd,hs,ht⟩ := mobile_line H'
  refine ⟨d,hd,ParallelPaint.congr hs hv hA,?_⟩
  intro a b
  filter_upwards [ht (color l m a) (color l m b),step_color l m a,step_color l m b]
    with n hn hn' hn''
  rwa [hn',hn''] at hn

theorem lemma71 [l.NeBot] (H : Tracks l A B m) (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n)) (he : Clean l m) :
    ∃ d ≠ 0, ParallelPaint Ω (color l m) d ∧
      ∀ s : Finset ↥A, ∀ᶠ n in l, ∀ a ∈ s, ∀ b ∈ s,
        det d ((m n a-a.val) - (m n b-b.val)) = 0 := by
  obtain ⟨d,hd,hs,ht⟩ := limiting_displacements H ha hc he
  refine ⟨d,hd,hs,fun s => finite_align (h := fun n (a : ↥A) => m n a-a.val) ?_ s⟩
  intro a b
  filter_upwards [ht b a] with n hn
  rwa [show m n a-a.val-(m n b-b.val) = error m n b-error m n a by unfold error; abel]

end PlanarTiling.Sites
