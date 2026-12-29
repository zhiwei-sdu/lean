import PlanarTiling.ExactBoard

/-! The lattice branch of Lemma 12.1. We only enlarge the candidate
set to the lattice saturation. Multiplying steps preserves the
product equation and puts every step in the allowed group. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Average Corner
open scoped Pointwise
variable {Ω S : Region} {L : AddSubgroup Plane} {f G : Config} {U V z : Plane}

theorem saturated_period (S : Region) (hz : z ∈ lattice U V) :
    Period (S - lattice U V) z := by
  intro x
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,b-z,(spanL U V).sub_mem hb hz,by change a-(b-z) = a-b+z; abel⟩
  · rintro ⟨a,ha,b,hb,he⟩
    change a-b = x+z at he
    exact ⟨a,ha,b+z,(spanL U V).add_mem hb hz,by change a-(b+z) = x; rw [← sub_sub,he,add_sub_cancel_right]⟩

theorem two_factors {s : Finset Plane} {v : Plane → Plane}
    (hf : f ≠ 0) (h : Shortest f s v) (hn : ¬∃ u, u ≠ 0 ∧ Invariant f u) :
    ∃ i ∈ s, ∃ j ∈ s, j ≠ i := by
  obtain ⟨i,hi⟩ := h.nonempty hf
  refine ⟨i,hi,?_⟩
  by_contra! hh
  have he : s.erase i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    exact (Finset.mem_erase.mp hj).1 (hh j (Finset.mem_erase.mp hj).2)
  have hp := h.invariant hi
  rw [he,piece_empty] at hp
  exact hn ⟨_,h.nz i hi,hp⟩

theorem lattice_target (ha : Admissible Ω) (hb : Binary f) (hf : f ≠ 0)
    (hr : Residues L (support f)) (hG : Binary G) (ht : TargetPeriods L G)
    (hc : Solves Ω f G) (h : LatticeCase f) (hn : ¬∃ u, u ≠ 0 ∧ Invariant f u) :
    ∃ g, Binary g ∧ LocFinite (support g) ∧ Solves Ω g G ∧ FullIn L g := by
  classical
  obtain ⟨U,V,hd,hs,s,v,hv,hl,hi⟩ := h
  let E := support f - lattice U V
  have hE : LocFinite E := coset_saturation hd hs
  have he : support f ⊆ E := fun x hx =>
    ⟨x,hx,0,(spanL U V).zero_mem,sub_zero _⟩
  have hne := (support_nonempty_iff.mpr hf).mono he
  obtain ⟨C,hC,heq,hper,hback⟩ := exact_board ha hne hE he hc hG ht
  obtain ⟨i,h1,j,h2,h3⟩ := two_factors hf hv hn
  choose! n hp hm using (fun k hk => hv.allowed_multiple hr (i := k) hk)
  let w := fun k => n k • v k
  have hw (k : Plane) (hk : k ∈ s) : w k ∈ C.allowed :=
    hper _ (hm k hk) (saturated_period _ ((spanL U V).nsmul_mem (hl k hk) _))
  have hwi (a : Plane) (ha : a ∈ s) (b : Plane) (hb : b ∈ s) (hne : b ≠ a) :
      det (w a) (w b) ≠ 0 := det_nsmul (hi _ ha _ hb hne) (hp _ ha) (hp _ hb)
  have hnz (k : Plane) (hk : k ∈ s) : w k ≠ 0 :=
    smul_ne_zero (hp _ hk).ne' (hv.nz k hk)
  have hz : piece f s w = 0 :=
    piece_dilate hv.kill (fun k _ => ⟨(n k:ℤ),(natCast_zsmul _ _).symm⟩)
  obtain ⟨g,hg,hs',hg',hg''⟩ := Board.periodize (C := C) (by rwa [hC]) hb
    (by rwa [hC]) heq hz hw hnz hwi (hw i h1) (hw j h2) (hwi _ h1 _ h2 h3) (hm i h1) (hm j h2)
  rw [hC] at hs'
  exact ⟨g,hg,hE.mono hs',hback g hs' hg',hg''⟩

theorem periodic_target (ha : Admissible Ω) (hb : Binary f)
    (hl : FLC (support f)) (hd : DenseSites (support f)) (hr : Residues L (support f))
    (hG : Binary G) (ht : TargetPeriods L G) (hc : Solves Ω f G) (hn : ∃ u ∈ L, u ≠ 0) :
    ∃ g, Binary g ∧ LocFinite (support g) ∧ Solves Ω g G ∧ FullIn L g := by
  rcases reduce_target ha hb hl hd hr ht hc hn with h|⟨g,hg,_,hD,hR,hS,hc',hp⟩
  · exact h
  exact lattice_target ha hg (support_nonempty_iff.mp hD.nonempty) hR hG ht hS hc' hp

end PlanarTiling.Shift
