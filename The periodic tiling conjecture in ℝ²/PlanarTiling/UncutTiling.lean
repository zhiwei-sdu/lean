import PlanarTiling.TraceAbscissa

/-! Switching the template at a given horizontal offset preserves the
unique covering center after the switch back to the spliced tile. -/
noncomputable section
namespace PlanarTiling.Splice
open PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}
variable {t s : Bool} {a b : Plane}

theorem cut_subset (t : Bool) : cut t ⊆ Ico (0:ℝ) 1 := by
  intro w hw
  cases t
  · exact ⟨hw.1,lt_trans hw.2 alpha_range.2⟩
  · exact ⟨alpha_range.1.le.trans hw.1,hw.2⟩

theorem in_cut {w : ℝ} (hw : w ∈ Ico 0 1) : ∃ t, w ∈ cut t := by
  rcases lt_or_ge w alpha with h|h
  · exact ⟨false,hw.1,h⟩
  · exact ⟨true,h,hw.2⟩

theorem trace_offset_unique (hc : Covers starTile Λ) (B : Cell Λ)
    {w z : ℝ} (hw : w ∈ Ico 0 1) (hz : z ∈ Ico 0 1)
    (ht : Trace Λ t (p.1-w) p.2) (hs : Trace Λ s (p.1-z) p.2) : w = z := by
  obtain ⟨i,hi⟩ := in_cut hw
  obtain ⟨j,hj⟩ := in_cut hz
  obtain ⟨n,a,ha,hn⟩ := trace_switch hc B ht i
  obtain ⟨m,b,hb,hm⟩ := trace_switch hc B hs j
  have hnp : p-a ∈ starTile := by simpa using hn.in_star hi
  have hmp : p-b ∈ starTile := by simpa using hm.in_star hj
  have he := (at_every_point star_admissible star_rectangles hc p).unique
    ⟨ha,hnp⟩ ⟨hb,hmp⟩
  subst b
  have hn' : p-a ∈ slab i n.val := by simpa using hn.in_slab hi
  have hm' : p-a ∈ slab j m.val := by simpa using hm.in_slab hj
  have he' := congrArg (fun n : ℕ => (n:ℝ)) (slab_unique hn' hm').1
  linarith [hn.1,hm.1]

theorem uncut_at (hc : Covers starTile Λ) (B : Cell Λ) (t : Bool) (p : Plane) :
    ∃! a : Plane, a ∈ Λ ∧ p-a ∈ template t := by
  obtain ⟨a,ha,s,m,hm,hx,hy⟩ := (at_every_point star_admissible star_rectangles hc p).exists
  let w := p.1-a.1-m
  have hw : w ∈ Ico 0 1 := cut_subset _ hx
  have h₀ : Trace Λ s (p.1-w) p.2 :=
    ⟨⟨m,List.mem_toFinset.mpr hm⟩,a,ha,by change _ = a.1 + (m:ℝ); unfold w; ring,
      (sectionBand_iff ..).mpr hy⟩
  obtain ⟨n,b,hb,h⟩ := trace_switch hc B h₀ t
  refine ⟨b,⟨hb,(template_mem t _).mpr ⟨n,?_,h.2⟩⟩,?_⟩
  · change p.1 - b.1 - n.val ∈ _
    rwa [show p.1-b.1-n.val = w by linarith [h.1]]
  rintro c ⟨hc',hc''⟩
  obtain ⟨k,hk,hu⟩ := (template_mem t _).mp hc''
  let z := p.1-c.1-k.val
  have h' : Hits t (p.1-z) p.2 k c := ⟨by unfold z; ring,hu⟩
  have he := trace_offset_unique (p := p) (z := z) hc B hw hk h₀
    (show Trace Λ t (p.1-z) p.2 from ⟨k,c,hc',h'⟩)
  rw [← he] at h'
  exact (hits_unique hc hc' hb h' h).1

theorem template_tilings (hc : Covers starTile Λ) (hf : Full Λ) (t : Bool) :
    Covers (template t) Λ := by
  obtain ⟨B⟩ := cell_of_full hc hf
  exact ⟨hc.1,Eventually.of_forall (uncut_at hc B t)⟩

end PlanarTiling.Splice
