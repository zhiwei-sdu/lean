import PlanarTiling.RowSeries

/-! A gap in the active row contributions forces all of them to
vanish. The proof uses the bottom edge of the first nonzero action
and the radical property, including in the presence of cancellation. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function

variable {h : Plane →+ ℝ} {P : ℝ → Pol} {f : Config} {A : ℝ}

theorem Graded.no_first (hp : Graded h P) (hb : CrossBound h A f) (hf : Limited f)
    (hz : RowsCancel P f) (hw : ∀ t, |t| ≤ A → act (P t) f = 0)
    {b : ℝ} (ha : A < b) : act (P b) f = 0 := by
  by_contra hn
  let E := {t | act (P t) f ≠ 0}
  have hE : LocFinite E := hp.actions f
  obtain ⟨s,hs,hs',hm⟩ := hE.first_above (show b ∈ E from hn) ha
  obtain ⟨δ,hδ,hd⟩ := hE.right_gap s
  let g := act (P s) f
  let T := h '' support g
  have ht : T.Nonempty := (support_nonempty_iff.mpr (show g ≠ 0 from hs)).image _
  have hlow : ∀ z ∈ T, s-A ≤ z := by
    rintro _ ⟨x,hx,rfl⟩
    have hh := (abs_le.mp ((hp.row s).band hb hx)).1
    linarith
  let c := sInf T
  have hc : s-A ≤ c := le_csInf ht hlow
  have hm' : ∀ z, g z ≠ 0 → c ≤ h z :=
    fun z he => csInf_le ⟨s-A,hlow⟩ (mem_image_of_mem h (show z ∈ support g from he))
  have hzero (x : Plane) (hx : h x < c+δ+s) : act (P s) (act (P s) f) x = 0 := by
    by_contra hx'
    obtain ⟨y,hy,he⟩ := (hp.row s).query hx'
    have hmin := hm' y hy
    have ho : ∀ t : ℝ, t ≠ s → act (P t) g x = 0 := by
      intro t ht'
      by_contra ht''
      have htE : t ∈ E := by
        intro e
        apply ht''
        unfold g
        rw [act_swap,e,act_zero_function]
      obtain ⟨z,hh,eq⟩ := (hp.row t).query ht''
      rcases lt_or_ge A t with h1|h1
      · have h2 := hd t htE (lt_of_le_of_ne (hm t htE h1) (Ne.symm ht'))
        linarith [hm' z hh]
      · have h2 : t < -A := by
          by_contra! h
          exact htE (hw t (abs_le.mpr ⟨h,h1⟩))
        have h3 := (abs_le.mp ((hp.row s).band hb hh)).2
        linarith
    have heq : RowsCancel P g := hp.commute hb hz (P s)
    exact hx' ((finsum_eq_single (fun t => act (P t) g x) s ho).symm.trans (heq x))
  have hv := (hp.row s).radical_below hf (c+δ) hzero
  have hbad : c+δ ≤ c := by
    apply le_csInf ht
    rintro _ ⟨x,hx,rfl⟩
    exact le_of_not_gt fun he => hx (hv x he)
  linarith

theorem Graded.gap (hp : Graded h P) (hb : CrossBound h A f) (hf : Limited f)
    (hz : RowsCancel P f) (hw : ∀ t, |t| ≤ A → act (P t) f = 0) :
    ∀ t, act (P t) f = 0 := by
  intro t
  rcases le_or_gt |t| A with ht|ht
  · exact hw _ ht
  rcases lt_or_ge A t with he|he
  · exact hp.no_first hb hf hz hw he
  have hb' : CrossBound (-h) A f := by
    intro x hx
    simpa only [AddMonoidHom.neg_apply,abs_neg] using hb x hx
  have hw' : ∀ s, |s| ≤ A → act (P (-s)) f = 0 :=
    fun s hs => hw _ (by rwa [abs_neg])
  have hl : A < -t := by
    by_contra! hn
    exact ht.not_ge (abs_le.mpr ⟨by linarith,he⟩)
  simpa only [neg_neg] using hp.reverse.no_first hb' hf hz.reverse hw' hl

end PlanarTiling.Shift
