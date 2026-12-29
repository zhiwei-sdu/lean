import PlanarTiling.Labels

/-! Two successive restrictions of the corner measure. The first picks
out the irrational cut. The second separates the two endpoint rates. -/
noncomputable section
namespace PlanarTiling.Corner
open Masks Mixed

def phase {G : Type} [AddCommGroup G] (f : G →+ ℝ) (c : ℝ) : GR G →+ GR G :=
  AddMonoidHom.mk' (fun a => part f a c) (by
    intro a b
    apply AddMonoidAlgebra.ext
    intro x
    change part f (a+b) c x = part f a c x + part f b c x
    rw [part_at,part_at,part_at]
    by_cases h : f x = c
    · rw [if_pos h,if_pos h,if_pos h]
      rfl
    · rw [if_neg h,if_neg h,if_neg h,zero_add])

theorem phase_single {G : Type} [AddCommGroup G] (f : G →+ ℝ) (z : ℝ) (x : G) :
    phase f z (AddMonoidAlgebra.single x 1) =
    if f x = z then AddMonoidAlgebra.single x 1 else 0 := by
  classical
  apply AddMonoidAlgebra.ext
  intro y
  change part f (AddMonoidAlgebra.single x 1) z y = _
  rw [part_at]
  by_cases h : x = y
  · subst y
    split <;> rfl
  · have e : (AddMonoidAlgebra.single x 1 : GR G) y = 0 := by simp [h]
    rw [e,ite_self]
    split
    · exact e.symm
    · rfl

theorem phase_atom {u v : Plane} (f : Tor u v →+ ℝ) (z : ℝ) (x : Plane) :
    phase f z (atom u v x) = if f (proj u v x) = z then atom u v x else 0 :=
  phase_single f z _

def rectEdge : RectIndex ↪ Edge where
  toFun i := (i.1.1,i.1.2.1,i.2)
  inj' := by
    rintro ⟨⟨t,m⟩,b⟩ ⟨⟨s,n⟩,c⟩ h
    change (t,m.val,b) = (s,n.val,c) at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨e,rfl⟩ := Prod.mk.inj h
    rw [show m=n from Subtype.ext e]

private theorem map_mem {ι : Type} [Fintype ι] (f : ι ↪ Edge) (e : Edge) :
    e ∈ Finset.univ.map f ↔ ∃ i, f i = e := by simp

theorem edge_image (e : Edge) : e ∈ Finset.univ.map rectEdge ↔ e.2.1 ∈ cols e.1 := by
  rw [map_mem]
  constructor
  · rintro ⟨i,rfl⟩
    exact Col.mem i.1.2
  · rintro h
    let i : RectIndex := (⟨e.1,⟨e.2.1,List.mem_toFinset.mpr h⟩⟩,e.2.2)
    exact ⟨i,rfl⟩

def cutPoint (n : ℕ) (y : ℝ) : Plane := ((n:ℝ)+alpha,y)

def cutPair (u v : Plane) (e : Edge) : GR (Tor u v) :=
  let p := atom u v (cutPoint e.2.1 (posEnd e.1 e.2.1 e.2.2))
  let q := atom u v (cutPoint e.2.1 (negEnd e.1 e.2.1 e.2.2))
  if e.1 then p-q else q-p

variable {d s t : ℝ}
local notation "U" => ((d,s) : Plane)
local notation "V" => ((0,t) : Plane)

theorem cut_col {ρ : ℝ →ₗ[ℚ] ℝ} (h₁ : ρ 1 = 0) (hα : ρ alpha ≠ 0)
    {f : Tor U V →+ ℝ} (hf : ∀ x y : ℝ, f (proj U V (x,y)) = ρ x)
    (b : Bool) (n : Col b) :
    phase f (ρ alpha) (four U V (⟨b,n⟩,false)) +
    phase f (ρ alpha) (four U V (⟨b,n⟩,true)) =
    cutPair U V (b,n.val,false) + cutPair U V (b,n.val,true) := by
  have hn : ρ n.val = 0 := nat_zero h₁ _
  cases b <;>
    simp only [four,xl,xr,yl,yr,leftX,rightX,bottom,topY,cutPair,posEnd,negEnd,
      cutPoint,map_sub,map_add,phase_atom,hf,hn,h₁,zero_add,
      if_neg (Ne.symm hα),if_true,if_false,Bool.false_eq_true,add_zero] <;>
    abel_nf

theorem cut_restriction {ρ : ℝ →ₗ[ℚ] ℝ} (h₁ : ρ 1 = 0) (hα : ρ alpha ≠ 0)
    {f : Tor U V →+ ℝ} (hf : ∀ x y : ℝ, f (proj U V (x,y)) = ρ x) :
    part f (signedCorners U V) (ρ alpha) = ∑ i : RectIndex, cutPair U V (rectEdge i) := by
  change phase f (ρ alpha) (signedCorners U V) = _
  rw [signedCorners,map_sum,byColumn,byColumn]
  exact congrArg₂ (fun a b : GR (Tor U V) => a+b)
    (Finset.sum_congr rfl (fun i _ => cut_col h₁ hα hf false i))
    (Finset.sum_congr rfl (fun i _ => cut_col h₁ hα hf true i))

end PlanarTiling.Corner
