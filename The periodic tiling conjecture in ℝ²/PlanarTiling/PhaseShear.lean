import PlanarTiling.PhaseStabilizer

/-! The induction step for polynomial phases. Tilt the sequence by
the slope z/m, and take the same compact limit before and after a
shift by m. The two constant errors then differ by the prescribed z. -/
noncomputable section
namespace PlanarTiling.Phase
open Function Set Filter Topology
variable {f g : Seq} {a b : T}

def tilt (s b : T) (f : Seq) : Seq := fun n => f n + n • s + b

theorem derive_tilt (s b : T) (f : Seq) :
    deriv (tilt s b f) = plus s (deriv f) := by
  funext n
  simp only [tilt,deriv,plus,add_smul,one_zsmul]
  abel

theorem tilt_lift (h : plus a (deriv f) ∈ hull (deriv f)) :
    ∃ b, tilt a b f ∈ hull f := by
  obtain ⟨g,hg,he⟩ := hull_lift h
  rw [← derive_tilt a 0 f] at he
  obtain ⟨b,rfl⟩ := same_deriv he
  have he : plus b (tilt a 0 f) = tilt a b f := by
    funext n
    simp only [tilt,plus,add_zero]
  exact ⟨b,by rwa [he] at hg⟩

theorem slope (z : T) : ∃ s : ℕ → T, Tendsto s (tailU : Filter ℕ) (𝓝 0) ∧
    ∀ᶠ m : ℕ in (tailU : Filter ℕ), (m:ℤ) • s m = z := by
  obtain ⟨r,rfl⟩ := onto z
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop r
  have ht := (continuous_frac.tendsto 0).comp (hh.mono_left tailU_le)
  rw [map_zero] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [(eventually_gt_atTop 0).filter_mono tailU_le] with m hm
  rw [comp_apply,← map_zsmul,zsmul_eq_mul,Int.cast_natCast,mul_div_cancel₀]
  exact_mod_cast hm.ne'

theorem tilt_limit {s c : ℕ → T} (hs : Tendsto s (tailU : Filter ℕ) (𝓝 0))
    (hc : Tendsto c (tailU : Filter ℕ) (𝓝 b)) (f : Seq) :
    Tendsto (fun m => tilt (s m) (c m) f) (tailU : Filter ℕ) (𝓝 (plus b f)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  simpa only [tilt,plus,smul_zero,add_zero] using
    ((tendsto_const_nhds (x := f n)).add (hs.const_smul n)).add hc

theorem shifted_tilt_limit {s c : ℕ → T} (hs : Tendsto s (tailU : Filter ℕ) (𝓝 0))
    (hz : ∀ᶠ m : ℕ in (tailU : Filter ℕ), (m:ℤ) • s m = a)
    (hc : Tendsto c (tailU : Filter ℕ) (𝓝 b))
    (hg : Tendsto (fun m : ℕ => shift m f) (tailU : Filter ℕ) (𝓝 g)) :
    Tendsto (fun m : ℕ => shift m (tilt (s m) (c m) f)) (tailU : Filter ℕ)
      (𝓝 (plus (a+b) g)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  have he := (tendsto_pi_nhds.mp hg n).add ((hs.const_smul n).add
    ((tendsto_const_nhds (x := a)).add hc))
  rw [smul_zero,zero_add] at he
  apply he.congr'
  filter_upwards [hz] with m hm
  simp only [shift,tilt,add_smul,hm,add_assoc]

theorem constants_step (h : ∀ t, plus t (deriv f) ∈ hull (deriv f))
    (hr : ∀ g ∈ hull f, deriv f ∈ hull (deriv g)) (z : T) : plus z f ∈ hull f := by
  obtain ⟨s,hs,hz⟩ := slope z
  choose c hh using (fun m => tilt_lift (h (s m)))
  obtain ⟨b,hb⟩ := tail_limit c
  obtain ⟨g,hg⟩ := tail_limit (fun m : ℕ => shift m f)
  have hg' := (hull_closed f).mem_of_tendsto hg (Eventually.of_forall fun _ => hull_shift _ _)
  have hb' := (hull_closed f).mem_of_tendsto (tilt_limit hs hb f) (Eventually.of_forall hh)
  have hk := (hull_closed f).mem_of_tendsto (shifted_tilt_limit hs hz hb hg)
    (Eventually.of_forall fun m => hull_move (hh m) m)
  simpa only [add_sub_cancel_right] using
    constants_sub (constants_descend hg' hk (hr _ hg')) hb'

end PlanarTiling.Phase
