import PlanarTiling.MinimalFactors

/-! The translational hull in the local matching convention. Small
corrections of a global translation can be absorbed in that translation.
All members of a minimal hull have the same set of finite patches. -/
noncomputable section
namespace PlanarTiling.Shift
open Function Set Metric
open scoped Pointwise
variable {f g k : Config}

theorem LocalCopy.refl (f : Config) : LocalCopy f f :=
  fun _ _ => ⟨0,by simp⟩

theorem LocalCopy.trans (hg : LocalCopy g f) (hf : LocalCopy f k) : LocalCopy g k := by
  intro W hw
  obtain ⟨a,ha⟩ := hg W hw
  obtain ⟨b,hb⟩ := hf _ (hw.add (finite_singleton a).isBounded)
  refine ⟨a+b,fun x hx => ?_⟩
  rw [ha x hx,hb _ (add_mem_add hx (mem_singleton a)),add_assoc]

theorem LocalCopy.dense (hg : LocalCopy g f) (hf : DenseSites (support f)) :
    DenseSites (support g) := by
  obtain ⟨R,hR,hr⟩ := hf
  refine ⟨R,hR,fun x => ?_⟩
  obtain ⟨a,ha⟩ := hg (ball x R) isBounded_ball
  obtain ⟨y,hy,hd⟩ := hr (x+a)
  have he : dist x (y-a) < R := by
    rw [dist_eq_norm,sub_sub_eq_add_sub]
    rwa [dist_eq_norm] at hd
  refine ⟨y-a,?_,he⟩
  rw [mem_support,ha _ (show y-a ∈ ball x R by rwa [mem_ball,dist_comm]),sub_add_cancel]
  exact hy

def patchHull (f : Config) : Set Config :=
  {g | ∀ R : ℝ, 0 < R → ∃ a b : Plane, ‖b‖ < R⁻¹ ∧
    ∀ x ∈ ball (0:Plane) R, g (x+b) = f (x+a)}

theorem mem_patchHull : g ∈ patchHull f ↔ LocalCopy g f := by
  constructor
  · intro h W hw
    obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball (0:Plane)).mp hw
    let R := |r| + 2
    have hR : 1 < R := by unfold R; linarith [abs_nonneg r]
    obtain ⟨a,b,hb,he⟩ := h R (by linarith)
    have hb' := hb.trans (inv_lt_one_of_one_lt₀ hR)
    refine ⟨a-b,fun x hx => ?_⟩
    have ht : x-b ∈ ball (0:Plane) R := by
      have h0 := mem_ball.mp (hr hx)
      rw [dist_zero_right] at h0
      rw [mem_ball,dist_zero_right]
      unfold R
      linarith [norm_sub_le x b,le_abs_self r]
    have e := he _ ht
    rwa [sub_add_cancel,sub_add_eq_add_sub,add_sub_assoc] at e
  · intro h R hr
    obtain ⟨a,ha⟩ := h (ball (0:Plane) R) isBounded_ball
    exact ⟨a,0,by simpa only [norm_zero] using inv_pos.mpr hr,by simpa using ha⟩

theorem minimalHull_iff (f : Config) :
    MinimalHull f ↔ ∀ g ∈ patchHull f, patchHull g = patchHull f := by
  constructor
  · intro h g hg
    have he := mem_patchHull.mp hg
    ext k
    rw [mem_patchHull,mem_patchHull]
    exact ⟨fun hk => hk.trans he,fun hk => hk.trans (h g he)⟩
  · intro h g hg
    rw [← mem_patchHull,h g (mem_patchHull.mpr hg),mem_patchHull]
    exact LocalCopy.refl f

theorem structured_copy (hl : FLC (support f)) (hb : Limited f)
    (hd : DenseSites (support f)) (hp : ProductZero f) :
    ∃ g, LocalCopy g f ∧ Structured g :=
  family_dichotomy (C := {g | LocalCopy g f}) (fun _ hg => LocalCopy.finite hg hl)
    (fun _ hg => LocalCopy.bounded hg hb) (fun _ hg => LocalCopy.dense hg hd)
    (fun _ hg _ hk => hk.local.trans hg) ⟨f,LocalCopy.refl f,hp⟩

end PlanarTiling.Shift
