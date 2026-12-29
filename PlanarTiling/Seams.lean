import PlanarTiling.Gaps

/-! A bounded pointed patch can be continued along a period to an
entire seam. The displacement between the seams respects the target. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Metric
variable {u d : Plane} {S : Region} {L : AddSubgroup Plane}

def areaMap (u : Plane) : Plane →+ ℝ where
  toFun := det u
  map_zero' := by simp [det]
  map_add' := by
    intro x y
    simp only [det,Prod.fst_add,Prod.snd_add]
    ring

theorem area_self (u : Plane) : areaMap u u = 0 := by
  change det u u = 0
  unfold det
  ring

theorem area_bound {Ω : Region} (hb : Bornology.IsBounded Ω) (u : Plane) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ω, |areaMap u x| < R := by
  have hd : Continuous (areaMap u) :=
    (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball (0:Plane)).mp hb
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0:Plane) r).bddAbove_image hd.abs.continuousOn
  refine ⟨|b|+1,by positivity,fun x hx => ?_⟩
  have he : |areaMap u x| ≤ b := hb (mem_image_of_mem _ (ball_subset_closedBall (hr hx)))
  linarith [le_abs_self b]

theorem seam_window (hu : u ≠ 0) (R : ℝ) :
    ∃ W : Region, Bornology.IsBounded W ∧
      ∀ x, |areaMap u x| < R → ∃ n : ℤ, x-n • u ∈ W := by
  obtain ⟨v,hv⟩ := det_surj u hu 1
  have hd : det u v ≠ 0 := hv ▸ one_ne_zero
  have hf : Continuous (frame u v) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hk : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  refine ⟨_,(hk.image hf).isBounded,?_⟩
  intro x hx
  let p := coords u v x
  have h2 : p.2 = areaMap u x := by change det u x / det u v = det u x; rw [hv,div_one]
  refine ⟨⌊p.1⌋,(Int.fract p.1,p.2),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩,?_⟩
  · rw [h2]
    exact ⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩
  · have he : frame u v p = x := frame_coords hd x
    rw [← he]
    simp only [frame,Int.fract,sub_smul,Int.cast_smul_eq_zsmul]
    abel

def ParallelSeams (S : Region) (u a d : Plane) (R : ℝ) : Prop :=
  ∀ x, |areaMap u (x-a)| < R → (x ∈ S ↔ x+d ∈ S)

theorem parallel_seams (hl : FLC S) (hd : DenseSites S) (hr : Residues L S)
    (hu : u ≠ 0) (hp : Period S u) (R : ℝ) :
    ∃ a d, d ∈ L ∧ R < areaMap u d ∧ ParallelSeams S u a d R := by
  obtain ⟨W,hW,hw⟩ := seam_window hu R
  obtain ⟨a,d,h1,h2,he⟩ := paired_patches hl hd hr hu hW R
  refine ⟨a,d,h1,h2,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := hw _ hx
  have e := he _ hn
  rw [show x-a-n • u+a = x-n • u by abel,sub_add_eq_add_sub] at e
  have eq (z : Plane) : z-n • u ∈ S ↔ z ∈ S := by
    simpa only [sub_add_cancel] using (hp.int_mul n) (z-n • u)
  rwa [eq,eq] at e

end PlanarTiling.Shift
