import PlanarTiling.LocalPartition

/-! Basic facts for passing from local invariance to global lines
of variation. The label set may be countably infinite. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

def Flat (p : Plane) (F : K → Config) : Prop :=
  ∃ c : K → ℤ, NearAE volume p (fun x => ∀ k, F k x = c k)

theorem Flat.eventually (h : Flat p F) : ∀ᶠ q in 𝓝 p, Flat q F := by
  obtain ⟨c,hc⟩ := h
  exact hc.eventually.mono fun _ hy => ⟨c,hy⟩

theorem Flat.straight (h : Flat p F) (d : Plane) : Straight p d F := by
  obtain ⟨c,hc⟩ := h
  exact AlongRay.straight ⟨fun k _ => c k,hc⟩

theorem move_tendsto (p z : Plane) :
    Tendsto (fun x => x+z) (𝓝 p ⊓ ae volume) (𝓝 (p+z) ⊓ ae volume) := by
  apply (continuous_id.add (continuous_const (y := z)) |>.tendsto p).inf
  simpa only [sub_neg_eq_add] using (plane_translate (-z)).quasiMeasurePreserving.tendsto_ae

theorem Straight.eventually (h : Straight p d F) : ∀ᶠ q in 𝓝 p, Straight q d F := by
  obtain ⟨r,hr,he⟩ := h
  filter_upwards [ball_mem_nhds _ hr] with q hq
  obtain ⟨s,hs,ht⟩ := Metric.isOpen_iff.mp isOpen_ball q hq
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro z hz hz'
  filter_upwards [he z hz (hz'.trans_le (min_le_left _ _))] with x hx hx'
  exact hx (ht (ball_subset_ball (min_le_right _ _) hx'))

theorem Straight.parallel (h : Straight p d F) (hd : d ≠ 0) (he : e ≠ 0)
    (hde : det d e = 0) : Straight p e F := by
  obtain ⟨a,rfl⟩ := PlanarTiling.parallel hd hde
  have ha : a ≠ 0 := fun h => he (by rw [h,zero_smul])
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun z hz => h z ?_⟩
  have eq : det (a • d) z = a*det d z := by
    simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [eq] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

theorem Straight.propagate (h : Straight p d F) (hp : ¬Flat p F) :
    ∀ᶠ z in 𝓝 (0:Plane), det d z = 0 → ¬Flat (p+z) F := by
  obtain ⟨r,hr,he⟩ := h
  filter_upwards [ball_mem_nhds _ hr] with z hz hdet hflat
  obtain ⟨c,hc⟩ := hflat
  apply hp
  refine ⟨c,nearAE_iff.mpr ?_⟩
  rw [mem_ball,dist_zero_right] at hz
  filter_upwards [(move_tendsto p z).eventually (nearAE_iff.mp hc),
    (he z hdet hz).filter_mono inf_le_right,
    (isOpen_ball.eventually_mem (mem_ball_self hr)).filter_mono inf_le_left] with x hx hy hb k
  exact (hy hb k).trans (hx k)

end PlanarTiling.Ray
