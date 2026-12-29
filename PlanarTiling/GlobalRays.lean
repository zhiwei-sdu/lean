import PlanarTiling.LongLines

/-! The plane-specific intersection argument selects a single
direction for every window, including the constant ones. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Filter Metric Function Topology MeasureTheory Shift
variable {K : Type*} {p q d e z : Plane} {F : K → Config}

theorem intersect_lines (p q : Plane) (hne : det d e ≠ 0) :
    ∃ a b : ℝ, p+a • d = q+b • e := by
  let z := coords d e (q-p)
  have he : z.1 • d + z.2 • e = q-p := frame_coords hne _
  refine ⟨z.1,-z.2,?_⟩
  rw [neg_smul,← sub_eq_add_neg,eq_sub_iff_add_eq,add_assoc,he]
  abel

theorem Directed.global [Countable K] (hm : ∀ k, Measurable (F k)) (h : Directed F) :
    ∃ d ≠ 0, ∀ p, Straight p d F := by
  by_cases hf : ∀ p, Flat p F
  · exact ⟨(0,1),fun he => one_ne_zero (congrArg Prod.snd he),fun p => (hf p).straight _⟩
  push_neg at hf
  obtain ⟨p,hp⟩ := hf
  obtain ⟨e,he,hes⟩ := h p
  refine ⟨e,he,?_⟩
  intro q
  by_cases hq : Flat q F
  · exact hq.straight _
  obtain ⟨d,hd,hds⟩ := h q
  apply hds.parallel hd he
  by_contra hn
  obtain ⟨a,b,hab⟩ := intersect_lines q p hn
  have h₁ := whole_line hm h hd (p := q) ⟨hq,hds⟩ a
  have h₂ := whole_line hm h he (p := p) ⟨hp,hes⟩ b
  rw [hab] at h₁
  exact h₁.1 (cross_flat hm h₁.2 h₂.2 hn)

theorem slide_near (h : ∀ q, Straight q d F) (p : Plane) (hz : det d z = 0) :
    NearAE volume p (fun x => ∀ k, F k x = F k (x+z)) := by
  let P := fun s t : ℝ => ∀ᶠ x in 𝓝 p ⊓ ae volume, ∀ k, F k (x+s • z) = F k (x+t • z)
  have ho (s : ℝ) (_ : s ∈ univ) : ∀ᶠ t in 𝓝[univ] s, P s t := by
    rw [nhdsWithin_univ]
    obtain ⟨r,hr,he⟩ := h (p+s • z)
    filter_upwards [(slide_line p z s).1.eventually (ball_mem_nhds _ hr)] with t ht
    rw [dist_zero_right] at ht
    have h₁ := he ((t-s) • z) (by rw [det_smul,hz,mul_zero]) ht
    have h₂ := (move_tendsto p (s • z)).eventually (nearAE_iff.mp ⟨r,hr,h₁⟩)
    filter_upwards [h₂] with x hx k
    simpa only [sub_smul,show (x+s • z)+(t • z-s • z) = x+t • z by abel] using hx k
  have h₀ : P 0 1 := isPreconnected_univ.induction₂ P ho
    (fun _ _ _ _ _ _ h₁ h₂ => (h₁.and h₂).mono fun _ hx k => (hx.1 k).trans (hx.2 k))
    (fun _ _ _ _ h₁ => h₁.mono fun _ hx k => (hx k).symm) (mem_univ _) (mem_univ _)
  apply nearAE_iff.mpr
  simpa only [P,zero_smul,one_smul,add_zero] using h₀

theorem slide_all (h : ∀ q, Straight q d F) (hz : det d z = 0) :
    ∀ᵐ x ∂volume, ∀ k, F k x = F k (x+z) := by
  filter_upwards [glue_ae (S := univ) (fun p _ => slide_near h p hz)] with x hx
  exact hx (mem_univ _)

end PlanarTiling.Ray
