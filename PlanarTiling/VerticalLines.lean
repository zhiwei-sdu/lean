import PlanarTiling.ForceSplit

/-! Lemma 8.1 starts with a bound that is uniform over *all*
vertically split complements. A full vertical line of attainable
differences gives just one possible horizontal coordinate. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

def axis : Plane := (0,1)

theorem axis_ne : axis ≠ 0 := by simp [axis]

theorem axis_zero (p : Plane) : det axis p = 0 ↔ p.1 = 0 := by simp [axis,det]

def cols (A : Region) : Set ℝ := Prod.fst '' A

def sliding (Ω : Region) : Set ℝ := {x | ∀ y : ℝ, (x,y) ∈ attainable Ω}

theorem segment_line {T : Finset Line}
    (h : ∀ᶠ t : ℝ in 𝓝 0, ∃ L ∈ T, Line.Contains L (p + t • d)) :
    ∃ L ∈ T, L.Contains p ∧ det L.dir d = 0 := by
  classical
  let S := T.filter (fun L => L.Contains p)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ L : ↥T, L.val.Contains (p+t • d) → L.val.Contains p := by
    apply eventually_all.mpr
    intro L
    by_cases he : L.val.Contains p
    · exact Eventually.of_forall fun _ _ => he
    have hc : Continuous (fun t : ℝ => det L.val.dir (p+t • d - L.val.point)) :=
      (continuous_det _).comp ((continuous_const.add
        (continuous_id'.smul continuous_const)).sub continuous_const)
    have ht := hc.tendsto 0
    rw [zero_smul,add_zero] at ht
    exact (ht.eventually_ne he).mono fun _ hn h' => (hn h').elim
  have h' : ∀ᶠ t : ℝ in 𝓝 0, ∃ L ∈ S, Line.Contains L (p + t • d) := by
    filter_upwards [he,h] with t ht hh
    obtain ⟨L,hL,hp⟩ := hh
    exact ⟨L,Finset.mem_filter.mpr ⟨hL,ht ⟨L,hL⟩ hp⟩,hp⟩
  obtain ⟨L,hL,hp⟩ := segment_direction h'
  exact ⟨L,(Finset.mem_filter.mp hL).1,(Finset.mem_filter.mp hL).2,hp⟩

theorem sliding_local (ha : Admissible Ω) : LocFinite (sliding Ω) := by
  intro W hw
  obtain ⟨R,hr,hsub⟩ := hw.subset_ball_lt 0 0
  obtain ⟨T,hT⟩ := finite_lines ha R
  apply (T.finite_toSet.image (fun L => L.point.1)).subset
  rintro x ⟨hx,hw⟩
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∃ L ∈ T, Line.Contains L ((x,0) + t • axis) := by
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
    rw [show (x,0) + t • axis = (x,t) by simp [axis]]
    apply hT
    exact ⟨hx t,by rw [mem_closedBall,Prod.dist_eq,max_le_iff]; exact ⟨(hsub hw).le,ht.le⟩⟩
  obtain ⟨L,hL,hp,hd⟩ := segment_line he
  have h₁ : L.dir.1 = 0 := by simpa only [det,axis,mul_one,mul_zero,sub_zero] using hd
  have h₂ : L.dir.2 ≠ 0 := fun h => L.nz (Prod.ext h₁ h)
  change det _ ((x,0)-L.point) = 0 at hp
  simp only [det,Prod.fst_sub,h₁,zero_mul,zero_sub,neg_eq_zero] at hp
  exact ⟨L,hL,(sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left h₂)).symm⟩

end PlanarTiling.Project
