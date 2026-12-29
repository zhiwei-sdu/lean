import PlanarTiling.StripCross
import PlanarTiling.Assembly

/-! Combine disjoint strip targets using dependent labels. Coinciding
centres even in different parts are ruled out by positive area. -/
noncomputable section
namespace PlanarTiling.Strip
open Set Function MeasureTheory Filter
variable {I : Type} [Fintype I] {Ω : Region} {N : ℝ} (L : I → Layer N)

def Partition (U : I → Set ℝ) : Prop :=
  ∀ᵐ p : Plane ∂volume, ∃! i, p.1 ∈ U i

abbrev Label := Σ i, ↥(L i).D

def entry (q : Label L × ℤ × ℤ) : Plane :=
  (L q.1.1).node (q.1.2,q.2.2,q.2.1)

theorem entry_indexed (ha : Admissible Ω) (hs : ∀ i, (L i).Valid Ω)
    (hp : Partition (fun i => (L i).U)) : Indexed Ω (entry L) := by
  have h : ∀ᵐ p ∂volume, ∀ i, Accounts Ω (L i).U (L i).node p :=
    ae_all_iff.mpr (fun i => (L i).labels ha (hs i))
  filter_upwards [h,hp] with p he he'
  obtain ⟨i,hi,hu⟩ := he'
  obtain ⟨⟨a,n,k⟩,ha'⟩ := (he i).1.mp hi
  refine ⟨(⟨i,a⟩,k,n),ha',?_⟩
  rintro ⟨⟨j,b⟩,l,m⟩ hj
  have eq := hu j ((he j).1.mpr ⟨(b,m,l),hj⟩)
  subst j
  have hv := (he i).2 (b,m,l) (a,n,k) hj ha'
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hv |>.imp_right Prod.mk.inj
  rfl

theorem strip_pieces (ha : Admissible Ω) (hs : ∀ i, (L i).Valid Ω)
    (hp : Partition (fun i => (L i).U)) :
    ∃ p : Pieces, Covers Ω (range p.point) ∧ Injective p.point ∧ CrossValues p.t := by
  classical
  have hi := entry_indexed L ha hs hp
  obtain ⟨_,⟨q,_,_⟩,_,_⟩ := hi.exists
  let e := (Fintype.equivFin (Label L)).symm
  let P : Pieces := {
    n := Fintype.card (Label L)
    positive := Fintype.card_pos_iff.mpr ⟨q⟩
    dir := (0,1)
    w := (N,0)
    orthogonal := by simp
    independent := by simp [det,(L q.1).Npos.ne']
    t := fun j => (L (e j).1).t
    tpos := fun j => (L (e j).1).tpos
    offset := fun j => (e j).2.val
    shift := fun j => (L (e j).1).s }
  let E := Equiv.prodCongr e (Equiv.refl (ℤ × ℤ))
  have eq : ∀ z, P.point z = entry L (E z) := by
    rintro ⟨j,a,b⟩
    change (e j).2.val + a • ((L (e j).1).t • ((0,1) : Plane)) +
      b • (((N,0) : Plane) + (L (e j).1).s • ((0,1) : Plane)) =
      (e j).2.val + a • (((0,(L (e j).1).t)) : Plane) + b • ((N,(L (e j).1).s) : Plane)
    simp [Prod.smul_mk,Prod.mk_add_mk]
  have hidx := hi.reindex E E.bijective eq
  refine ⟨P,hidx.covers,hidx.injective ha,?_⟩
  intro i j
  exact Layer.cross_values _ _ ha (hs (e i).1) (hs (e j).1) (e i).2 (e j).2

end PlanarTiling.Strip
