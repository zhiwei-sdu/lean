import PlanarTiling.Targets

/-! Two arbitrarily far apart copies of one finite pattern, with the
displacement constrained to a subgroup of allowed translations. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Metric
open scoped Pointwise

theorem far_pair {X Y : Type*} {S : Set X} {T : Set Y}
    (p : X → ℝ) (h : ∀ r, ∃ x ∈ S, r < p x) (c : X → Y)
    (ht : T.Finite) (hc : MapsTo c S T) (r : ℝ) :
    ∃ x ∈ S, ∃ y ∈ S, c x = c y ∧ r < p y - p x := by
  classical
  letI : Nonempty X := ⟨(h 0).choose⟩
  have ht' : (c '' S).Finite := ht.subset (mapsTo_iff_image_subset.mp hc)
  have hp : ∀ t ∈ c '' S, ∃ x ∈ S, c x = t := fun _ hx => hx
  choose! a ha he using hp
  obtain ⟨b,hb⟩ := (ht'.image (fun t => p (a t))).bddAbove
  obtain ⟨y,hy,hr⟩ := h (r+b)
  have hm := mem_image_of_mem c hy
  have hl : p (a (c y)) ≤ b := hb (mem_image_of_mem _ hm)
  exact ⟨_,ha _ hm,y,hy,he _ hm,by linarith⟩

variable {u : Plane} {S W : Region} {L : AddSubgroup Plane}

theorem DenseSites.transverse (h : DenseSites S) (hu : u ≠ 0) (r : ℝ) :
    ∃ x ∈ S, r < det u x := by
  obtain ⟨R,_,h⟩ := h
  have hd : Continuous (det u) :=
    (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).bddAbove_image hd.continuousOn
  obtain ⟨x,hx⟩ := det_surj u hu (r+B+1)
  obtain ⟨y,hy,hr⟩ := h x
  have hm : x-y ∈ closedBall (0:Plane) R := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hr.le
  have h2 : det u (x-y) ≤ B := hB (mem_image_of_mem _ hm)
  have e : det u (x-y) = det u x - det u y := by
    simp only [det,Prod.fst_sub,Prod.snd_sub]
    ring
  exact ⟨y,hy,by linarith⟩

def pointed (S W : Region) (a : Plane) : Region := {x | x ∈ W ∧ x+a ∈ S}

theorem paired_patches (hl : FLC S) (hd : DenseSites S) (hr : Residues L S)
    (hu : u ≠ 0) (hw : Bornology.IsBounded W) (r : ℝ) :
    ∃ a d : Plane, d ∈ L ∧ r < det u d ∧
      ∀ x ∈ W, (x+a ∈ S ↔ x+a+d ∈ S) := by
  classical
  obtain ⟨R,hR,hc⟩ := hr
  choose! c hc he using hc
  have ht (a : Plane) (ha : a ∈ S) : pointed S W a ⊆ (S-S) ∩ W := by
    rintro x ⟨h1,h2⟩
    exact ⟨⟨x+a,h2,a,ha,add_sub_cancel_right _ _⟩,h1⟩
  have hf := hR.prod (hl W hw).powerset
  obtain ⟨a,ha,b,hb,eq,hn⟩ := far_pair _ (hd.transverse hu)
    (fun x => (c x,pointed S W x)) hf (fun x hx => ⟨hc _ hx,ht x hx⟩) r
  obtain ⟨e1,e2⟩ := Prod.mk.inj eq
  refine ⟨a,b-a,?_,?_,?_⟩
  · have hh := L.sub_mem (he _ hb) (he _ ha)
    rwa [e1,sub_sub_sub_cancel_right] at hh
  · have ed : det u (b-a) = det u b - det u a := by
      simp only [det,Prod.fst_sub,Prod.snd_sub]
      ring
    rwa [ed]
  · intro x hx
    have hey : x ∈ pointed S W a ↔ x ∈ pointed S W b := by rw [e2]
    simpa only [pointed,mem_setOf_eq,hx,true_and,show x+a+(b-a) = x+b by abel] using hey

end PlanarTiling.Shift
