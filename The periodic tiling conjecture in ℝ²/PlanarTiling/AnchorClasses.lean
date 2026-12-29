import PlanarTiling.PatchHull

/-! Anchors modulo a group of allowed translations. In a patch limit
one fixed change of origin suffices for all the windows at once. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function
open scoped Pointwise
variable {L : AddSubgroup Plane} {S : Region} {f g : Config}

def Residues (L : AddSubgroup Plane) (S : Region) : Prop :=
  ∃ R : Region, R.Finite ∧ ∀ x ∈ S, ∃ r ∈ R, x-r ∈ L

def Along (L : AddSubgroup Plane) (g f : Config) : Prop :=
  ∀ W : Region, Bornology.IsBounded W → ∃ a ∈ L, ∀ x ∈ W, g x = f (x+a)

theorem all_residues (S : Region) : Residues ⊤ S :=
  ⟨{0},finite_singleton _,fun _ _ => ⟨0,rfl,by simp⟩⟩

theorem Along.local (h : Along L g f) : LocalCopy g f := by
  intro W hw
  obtain ⟨a,_,ha⟩ := h W hw
  exact ⟨a,ha⟩

theorem Along.residues (h : Along L g f) (hr : Residues L (support f)) :
    Residues L (support g) := by
  obtain ⟨R,hR,he⟩ := hr
  refine ⟨R,hR,fun x hx => ?_⟩
  obtain ⟨a,ha,hf⟩ := h _ (finite_singleton x).isBounded
  obtain ⟨r,h1,h2⟩ := he (x+a) (by rwa [mem_support,← hf x rfl])
  exact ⟨r,h1,by simpa only [add_sub_right_comm x a r,add_sub_cancel_right] using L.sub_mem h2 ha⟩

theorem LocalCopy.aligned (h : LocalCopy g f) (hr : Residues L (support f)) (hn : g ≠ 0) :
    ∃ c : Plane, Along L (move g c) f := by
  classical
  obtain ⟨x,hx⟩ := support_nonempty_iff.mpr hn
  obtain ⟨R,hR,he⟩ := hr
  by_contra hn'
  have hf (r : Plane) (_ : r ∈ R) : ¬Along L (move g (x-r)) f := fun hc => hn' ⟨x-r,hc⟩
  unfold Along at hf
  push Not at hf
  choose! W hw hw' using hf
  have hb := (Bornology.isBounded_biUnion (f := fun r => W r + {x-r}) hR).mpr
    (fun r h1 => (hw r h1).add (finite_singleton _).isBounded)
  obtain ⟨a,ha⟩ := h _ (hb.insert x)
  obtain ⟨r,h1,h2⟩ := he (x+a) (by rwa [mem_support,← ha x (mem_insert _ _)])
  obtain ⟨z,hz,hne⟩ := hw' r h1 _ h2
  apply hne
  change g (z+(x-r)) = _
  rw [ha _ (mem_insert_of_mem _ (mem_biUnion h1 (add_mem_add hz (mem_singleton _))))]
  congr 1
  abel

theorem move_zero (p : Pol) (f : Config) (a : Plane) :
    act p (move f a) = 0 ↔ act p f = 0 := by
  constructor
  · intro h
    funext x
    have he := congrFun h (x-a)
    rwa [move_act,sub_add_cancel] at he
  · intro h
    funext x
    rw [move_act,h,Pi.zero_apply,Pi.zero_apply]

theorem Structured.move_by (h : Structured f) (a : Plane) : Structured (move f a) := by
  rcases h with ⟨u,hu,hp⟩|⟨U,V,hd,⟨R,hr,hR⟩,s,v,hw,hv,hi⟩
  · exact Or.inl ⟨u,hu,fun x => by simp only [move,add_right_comm x u a,hp _]⟩
  refine Or.inr ⟨U,V,hd,⟨_,hr.image (fun r => r-a),?_⟩,s,v,
    ⟨hw.nz,(move_zero _ f a).mpr hw.kill,?_⟩,hv,hi⟩
  · intro y hy
    obtain ⟨r,h1,h2⟩ := hR (y+a) hy
    exact ⟨r-a,⟨r,h1,rfl⟩,by rwa [sub_sub_eq_add_sub]⟩
  · exact fun t w hn he => hw.minimal t w hn ((move_zero _ f a).mp he)

theorem structured_along (hl : FLC (support f)) (hb : Limited f)
    (hd : DenseSites (support f)) (hr : Residues L (support f)) (hp : ProductZero f) :
    ∃ g, Along L g f ∧ Structured g := by
  obtain ⟨g,hg,hs⟩ := structured_copy hl hb hd hp
  obtain ⟨a,ha⟩ := hg.aligned hr (support_nonempty_iff.mp (hg.dense hd).nonempty)
  exact ⟨move g a,ha,hs.move_by a⟩

end PlanarTiling.Shift
