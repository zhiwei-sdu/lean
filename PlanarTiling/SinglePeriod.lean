import PlanarTiling.Repeat

/-! A single period suffices in the FLC case when the centers have
finitely many residues modulo the allowed displacement group. -/
noncomputable section
namespace PlanarTiling.Shift
open Function Set
open scoped Pointwise

variable {u a d : Plane} {f G : Config} {Ω Λ : Region} {L : AddSubgroup Plane}

theorem repeated_locFinite (hl : LocFinite (support f)) (hd : 0 < areaMap u d) (a : Plane) :
    LocFinite (support (repeatStrip f u a d)) := by
  intro W hw
  obtain ⟨R,_,hr⟩ := area_bound (hw.sub (finite_singleton a).isBounded) u
  let K := Icc ⌊-R / areaMap u d⌋ ⌊R / areaMap u d⌋
  have hk : K.Finite := finite_Icc _ _
  have ht := hl.add_finite (hk.image (fun n => n • d))
  apply (ht _ hw).subset
  rintro x ⟨hx,hxW⟩
  have hb := abs_lt.mp (hr (x-a) (sub_mem_sub hxW (mem_singleton a)))
  have hi : stripIndex u a d x ∈ K := by
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hb.1.le hd.le),
      Int.floor_mono (div_le_div_of_nonneg_right hb.2.le hd.le)⟩
  exact ⟨⟨roll u a d x,hx,_,mem_image_of_mem _ hi,sub_add_cancel _ _⟩,hxW⟩

theorem Residues.multiple (hr : Residues L (support f)) (hn : f ≠ 0)
    (hu : u ≠ 0) (hp : Invariant f u) : ∃ v ∈ L, v ≠ 0 ∧ Invariant f v := by
  classical
  obtain ⟨x,hx⟩ := support_nonempty_iff.mpr hn
  obtain ⟨R,hR,h⟩ := hr
  choose r he hm using fun n : ℤ => h _ (((hp.zsmul n).period x).mp hx)
  have hh : MapsTo r univ R := fun n _ => he n
  obtain ⟨m,_,n,_,hne,eq⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo hh hR
  refine ⟨(m-n) • u,?_,smul_ne_zero (sub_ne_zero.mpr hne) hu,hp.zsmul _⟩
  have e := L.sub_mem (hm m) (hm n)
  rw [eq,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] at e
  rwa [sub_zsmul]

def FullIn (L : AddSubgroup Plane) (f : Config) : Prop :=
  ∃ u ∈ L, ∃ d ∈ L, det u d ≠ 0 ∧ Invariant f u ∧ Invariant f d

theorem FullIn.full (h : FullIn L f) : Full (support f) := by
  obtain ⟨u,_,d,_,hd,h1,h2⟩ := h
  exact ⟨u,d,hd,h1.period,h2.period⟩

theorem single_period_target (ha : Bornology.IsBounded Ω) (hb : Binary f)
    (hl : FLC (support f)) (hd : DenseSites (support f)) (hr : Residues L (support f))
    (ht : TargetPeriods L G) (hc : Solves Ω f G) (hp : ∃ u, u ≠ 0 ∧ Invariant f u) :
    ∃ g, Binary g ∧ LocFinite (support g) ∧ Solves Ω g G ∧ FullIn L g := by
  obtain ⟨v,hv,he⟩ := hp
  obtain ⟨u,hL,hu,hp⟩ := hr.multiple (support_nonempty_iff.mp hd.nonempty) hv he
  obtain ⟨R,hR,h⟩ := area_bound ha u
  obtain ⟨a,d,hd',hw,hs⟩ := parallel_seams hl hd hr hu hp.period R
  exact ⟨repeatStrip f u a d,hb.repeated _ _ _,repeated_locFinite hl.localfinite (hR.trans hw) _,
    repeat_solves hR h hw hb hs ht hd' hc,u,hL,d,hd',(hR.trans hw).ne',
    repeated_periods hp (hR.trans hw) a⟩

theorem full_of_periodic_flc (ha : Admissible Ω) (hc : Covers Ω Λ) (hl : FLC Λ)
    (hp : HasPeriod Λ) : ∃ Γ, Covers Ω Γ ∧ Full Γ := by
  obtain ⟨u,hu,hp⟩ := hp
  have he : Invariant (lamp Λ) u := by
    intro x
    by_cases h : x ∈ Λ
    · rw [lamp_on h,lamp_on ((hp _).mp h)]
    · rw [lamp_off h,lamp_off (mt (hp _).mpr h)]
  have ht : TargetPeriods ⊤ 1 := fun _ _ _ => rfl
  obtain ⟨g,hg,hf,hs,hw⟩ := single_period_target ha.1 (lamp_binary Λ)
    (by rwa [lamp_support]) (by rw [lamp_support]; exact dense_of_tiling ha hc)
    (all_residues _) ht (conv_one hc) ⟨u,hu,he⟩
  exact ⟨support g,hs.covers hg hf.countable,hw.full⟩

end PlanarTiling.Shift
