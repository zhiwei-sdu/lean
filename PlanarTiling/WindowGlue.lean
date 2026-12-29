import PlanarTiling.ConstantBall

/-! Glue almost everywhere statements from open windows.
Second countability is used only to obtain a countable subcover. -/
noncomputable section
namespace PlanarTiling.Shift
open Set MeasureTheory Topology Metric Filter
variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] {μ : Measure G}
    {p : G} {S : Set G} {P Q : G → Prop} {f : G → ℤ}

def NearAE (μ : Measure G) (p : G) (P : G → Prop) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᵐ x ∂μ, x ∈ ball p r → P x

theorem NearAE.eventually (h : NearAE μ p P) : ∀ᶠ y in 𝓝 p, NearAE μ y P := by
  obtain ⟨r,hr,he⟩ := h
  filter_upwards [ball_mem_nhds p hr] with y hy
  obtain ⟨s,hs,ht⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
  refine ⟨s,hs,?_⟩
  filter_upwards [he] with x hx hx'
  exact hx (ht hx')

theorem NearAE.and (h : NearAE μ p P) (k : NearAE μ p Q) :
    NearAE μ p (fun x => P x ∧ Q x) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := k
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [he,hf] with x hx hy h'
  exact ⟨hx (ball_subset_ball (min_le_left _ _) h'),hy (ball_subset_ball (min_le_right _ _) h')⟩

theorem NearAE.mono (h : NearAE μ p P) (hp : ∀ x, P x → Q x) : NearAE μ p Q := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r,hr,he.mono fun x hx hx' => hp x (hx hx')⟩

theorem glue_ae [SecondCountableTopology G] (h : ∀ p ∈ S, NearAE μ p P) :
    ∀ᵐ x ∂μ, x ∈ S → P x := by
  choose r hr he using fun p : ↥S => h p p.property
  let U := fun p : ↥S => ball p.val (r p)
  have hl : IsLindelof S := IsLindelof.of_coe
  obtain ⟨s,hs,hsub⟩ := hl.elim_countable_subcover U (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  letI := hs.to_subtype
  filter_upwards [ae_all_iff.mpr (fun i : ↥s => he i.val)] with x hx hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hsub hx')
  obtain ⟨hi',hi''⟩ := mem_iUnion.mp hi
  exact hx ⟨i,hi'⟩ hi''

variable [μ.IsOpenPosMeasure]

theorem NearAE.exists (h : NearAE μ p P) : ∃ x, P x := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨x,hx,hx'⟩ :=
    ((frequently_ae_iff.mpr (measure_ball_pos μ p hr).ne').and_eventually he).exists
  exact ⟨x,hx' hx⟩

theorem constant_glue [SecondCountableTopology G]
    (hs : IsPreconnected S) (h : ∀ x ∈ S, ConstantNear μ x f) : ConstantOn μ S f := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨p,hp⟩ := hn
    have ho (x) (hx : x ∈ S) : ∃ c, NearAE μ x (fun y => f y = c) := by
      obtain ⟨r,hr,c,hc⟩ := h x hx
      exact ⟨c,r,hr,hc⟩
    choose c hc using fun x : ↥S => ho x x.property
    let g : G → ℤ := fun x => if h : x ∈ S then c ⟨x,h⟩ else 0
    have hg (x) (hx : x ∈ S) : NearAE μ x (fun y => f y = g x) := by
      simpa only [g,dif_pos hx] using hc ⟨x,hx⟩
    have he (x) (hx : x ∈ S) : ∀ᶠ y in 𝓝[S] x, g x = g y := by
      filter_upwards [(hg x hx).eventually.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hy'
      obtain ⟨z,h₁,h₂⟩ := (hy.and (hg y hy')).exists
      exact h₁.symm.trans h₂
    refine ⟨g p,glue_ae ?_⟩
    intro x hx
    have eq := hs.induction₂ (fun a b => g a = g b) he
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hx hp
    rw [← eq]
    exact hg x hx
  · exact ⟨0,Eventually.of_forall fun x hx => (hn ⟨x,hx⟩).elim⟩

end PlanarTiling.Shift
