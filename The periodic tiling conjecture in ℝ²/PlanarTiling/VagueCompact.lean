import PlanarTiling.VagueOrbit

/-! Compactness of a bounded integer orbit with FLC support.
Either every bounded window empties out or a bounded anchor survives.
Only the second alternative uses compactness of the pointed patches. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}

theorem moved_move (f : Config) (p q : Plane) :
    move (move f p) q = move f (q+p) := by
  funext z
  simp only [move,add_assoc]

theorem orbit_limit (hf : FLC (support f)) (hb : Limited f) (u : Ultrafilter X)
    (v : X → Plane) :
    ∃ g, LocalCopy g f ∧ Tendsto (fun i => read (move f (v i))) (u : Filter X) (𝓝 (read g)) := by
  classical
  let l := (u : Filter X)
  by_cases h : ∃ W : Region, Bornology.IsBounded W ∧
      ∀ᶠ i in l, ∃ p ∈ W, p+v i ∈ support f
  · obtain ⟨W,hw,hh⟩ := h
    obtain ⟨i,z,_,hz⟩ := hh.exists
    have hg (j) : ∃ a ∈ support f, (∃ p ∈ W, p+v j ∈ support f) → a-v j ∈ W := by
      by_cases h' : ∃ p ∈ W, p+v j ∈ support f
      · obtain ⟨p,hp,hp'⟩ := h'
        exact ⟨p+v j,hp',fun _ => by rwa [add_sub_cancel_right]⟩
      exact ⟨_,hz,fun h'' => (h' h'').elim⟩
    choose a ha ha' using hg
    obtain ⟨p,_,hp⟩ := compact_limit hw.isCompact_closure u (fun i => a i-v i)
      (hh.mono fun i hi => subset_closure (ha' i hi))
    obtain ⟨g,hg⟩ := pointed_compact hf hb ha u
    refine ⟨move g (-p),(move_copy _ _).trans hg.local,?_⟩
    apply (moved_limit (hg.local.finite hf).localfinite hg hp.neg).congr'
    exact Eventually.of_forall fun j => by
      simp only [moved_move,neg_sub,sub_add_cancel]
  have he (W : Region) (hw : Bornology.IsBounded W) :
      ∀ᶠ i in l, ∀ p ∈ W, f (p+v i) = 0 := by
    by_contra he'
    apply h
    refine ⟨W,hw,?_⟩
    have hu := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he')
    push_neg at hu
    exact hu
  refine ⟨0,?_,?_⟩
  · intro W hw
    obtain ⟨i,hi⟩ := (he W hw).exists
    exact ⟨v i,fun x hx => (hi x hx).symm⟩
  apply tendsto_pi_nhds.mpr
  intro φ
  apply tendsto_const_nhds.congr'
  filter_upwards [he _ (Test.bounded φ)] with i hi
  exact read_eq φ fun x hx => (hi x hx).symm

theorem hull_as_copies (hf : FLC (support f)) (hb : Limited f) :
    hull f = read '' {g | LocalCopy g f} := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨u,hu,huy⟩ := mem_closure_iff_ultrafilter.mp hy
    let L := fun p => read (move f p)
    have he : ∀ᶠ z in (u : Filter Data), z ∈ range L := hu
    let v := Function.invFun L
    have hp : Tendsto (fun z => read (move f (v z))) (u : Filter Data) (𝓝 y) := by
      have ht : Tendsto id (u : Filter Data) (𝓝 y) := by rwa [Tendsto,map_id]
      exact ht.congr' (he.mono fun z hz => (invFun_eq hz).symm)
    obtain ⟨g,hg,h'⟩ := orbit_limit hf hb u v
    exact ⟨g,hg,tendsto_nhds_unique h' hp⟩
  rintro ⟨g,hg,rfl⟩
  exact copy_into hg

theorem into_iff_copy (hf : FLC (support f)) (hb : Limited f)
    (hg : LocFinite (support g)) : read g ∈ hull f ↔ LocalCopy g f := by
  refine ⟨fun h => ?_,copy_into⟩
  rw [hull_as_copies hf hb] at h
  obtain ⟨k,hk,he⟩ := h
  change LocalCopy k f at hk
  exact read_injective (hk.finite hf).localfinite hg he ▸ hk

end PlanarTiling.Vague
