import PlanarTiling.Cut

/-! Pointwise endpoint identities for all real labels, with the offset
of the cut retained until evaluation on the original plane. -/

noncomputable section
namespace PlanarTiling.Corner
open Masks Mixed

variable {d s t : ℝ}

theorem both_ends {d s t : ℝ} {f : Tor (d,s) (0,t) →+ ℝ} {r : ℝ}
    (hf : ∀ (x : ℝ) (n : ℕ) (q : ℤ),
      f (proj (d,s) (0,t) (x,(q:ℝ)/D + beta*n)) = r*x + n)
    (b : Bool) (m : ℕ) (k : Bool) :
    f (proj (d,s) (0,t) (m,posEnd b m k)) = label r (b,m,k) ∧
    f (proj (d,s) (0,t) (m,negEnd b m k)) = label r (b,m,k) := by
  let g := fun y : ℝ => f (proj (d,s) (0,t) ((m:ℝ),y))
  have haux (q j : ℕ) : g (height b + ((q:ℝ)/D + beta*j)) = r*m + j := by
    let a : ℤ := if b then D else 0
    have he : (a:ℝ)/D = height b := by
      cases b <;> simp [a,height,parameters.2.2.2]
    have hq := hf m j (a+(q:ℤ))
    push_cast at hq
    rw [add_div,he,add_assoc] at hq
    exact hq
  have hz (q : ℕ) : g (height b+(q:ℝ)/D) = r*m := by simpa using haux q 0
  cases k
  · change g (height b + (cell' b m:ℝ)/D) = r*m ∧
      g (height b + ((cell b m:ℝ)+1)/D) = r*m
    exact ⟨hz _,by simpa using hz (cell b m+1)⟩
  · change g (height b+((cell b m:ℝ)/D + beta*m)) = (r+1)*m ∧
      g (height b+((cell' b m:ℝ)/D + beta*m)) = (r+1)*m
    rw [haux,haux,add_mul,one_mul]
    exact ⟨rfl,rfl⟩

theorem phase_cut {g : Tor ((d,s) : Plane) ((0,t) : Plane) →+ ℝ} {r : ℝ}
    (hg : ∀ (x : ℝ) (n : ℕ) (q : ℤ),
      g (proj ((d,s) : Plane) ((0,t) : Plane) (x,(q:ℝ)/D + beta*n)) = r*x + n)
    (z : ℝ) (e : Edge) :
    phase g (z + g (proj ((d,s) : Plane) ((0,t) : Plane) (alpha,0))) (cutPair ((d,s) : Plane) ((0,t) : Plane) e) =
      if label r e = z then cutPair ((d,s) : Plane) ((0,t) : Plane) e else 0 := by
  obtain ⟨b,n,j⟩ := e
  obtain ⟨hp,hq⟩ := both_ends hg b n j
  have hw (y : ℝ) : g (proj ((d,s) : Plane) ((0,t) : Plane) (cutPoint n y)) =
      g (proj ((d,s) : Plane) ((0,t) : Plane) ((n:ℝ),y)) + g (proj ((d,s) : Plane) ((0,t) : Plane) (alpha,0)) := by
    rw [show cutPoint n y = ((n:ℝ),y)+(alpha,0) by simp [cutPoint],map_add,map_add]
  cases b <;>
    simp only [cutPair,Bool.false_eq_true,if_true,if_false,map_sub,
      phase_atom,hw,hp,hq,add_left_inj] <;>
    split <;> simp

private theorem sub_coeff {G : Type} [AddCommGroup G] (a b : GR G) (x : G) :
    (a-b) x = a x - b x := rfl
variable {Λ : Region}

theorem cut_eval (hu : Period Λ ((d,s) : Plane)) (hv : Period Λ ((0,t) : Plane))
    (hs : (proj ((d,s) : Plane) ((0,t) : Plane) '' Λ).Finite) (x : Plane) (e : Edge) :
    (atomic hs * cutPair ((d,s) : Plane) ((0,t) : Plane) e) (proj ((d,s) : Plane) ((0,t) : Plane) (x+(alpha,0))) =
      if e.1 then jump Λ x e else -jump Λ x e := by
  have hw (n : ℕ) (y : ℝ) : x+(alpha,0)-cutPoint n y = x-((n:ℝ),y) := by
    ext <;> simp [cutPoint]
  obtain ⟨b,n,j⟩ := e
  cases b <;> simp only [cutPair,Bool.false_eq_true,if_true,if_false,
    mul_sub,sub_coeff,translated hu hv hs,hw]
  · rw [← neg_sub]
    rfl
  · rfl

private theorem collect {ι G : Type} [Fintype ι] [AddCommGroup G] (ix : ι ↪ Edge)
    (p : Edge → GR G) (q : Edge → ℤ) (g : G) (h : ∑ i : ι, p (ix i) = 0)
    (hp : ∀ e, q e = p e g) : ∑ e ∈ Finset.univ.map ix, q e = 0 := by
  rw [Finset.sum_map]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => hp (ix i)) ?_
  rw [← at_sum,h]
  rfl

theorem edge_of_labels (hc : Covers starTile Λ)
    (hd : d ≠ 0) (ht : 0 < t) (hu : Period Λ ((d,s) : Plane)) (hv : Period Λ ((0,t) : Plane))
    {ρ : ℝ →ₗ[ℚ] ℝ} (hρ : ρ d = 0) (h₁ : ρ 1 = 0) (hα : ρ alpha ≠ 0)
    {c : ℤ} (he : (c:ℝ) = D*t) : EdgeData Λ := by
  classical
  have hind : det ((d,s) : Plane) ((0,t) : Plane) ≠ 0 := by simpa [det] using mul_ne_zero hd ht.ne'
  obtain ⟨f,hf⟩ := horizontal_axis_label (s := s) (t := t) hρ
  obtain ⟨g,r,hg⟩ := edge_axis_label (s := s) hd hα h₁ he
  have hs := projected_finite star_admissible hc hind hu hv
  have hcut := separated_corners hc hind hu hv f (ρ alpha)
  rw [cut_restriction h₁ hα hf] at hcut
  refine ⟨r,Finset.univ.map rectEdge,edge_image,?_⟩
  intro z x
  let w := z + g (proj ((d,s) : Plane) ((0,t) : Plane) (alpha,0))
  have hsum := separate g hcut w
  change atomic hs * phase g w (∑ i : RectIndex, cutPair ((d,s) : Plane) ((0,t) : Plane) (rectEdge i)) = 0 at hsum
  rw [map_sum,Finset.mul_sum] at hsum
  refine collect rectEdge (fun e => atomic hs * phase g w (cutPair ((d,s) : Plane) ((0,t) : Plane) e))
    (fun e => if label r e = z then (if e.1 then jump Λ x e else -jump Λ x e) else 0)
    (proj ((d,s) : Plane) ((0,t) : Plane) (x+(alpha,0))) hsum ?_
  intro i
  dsimp only [w]
  rw [phase_cut hg]
  by_cases h : label r i = z
  · rw [if_pos h,if_pos h,cut_eval hu hv hs]
  · rw [if_neg h,if_neg h,mul_zero]
    rfl

end PlanarTiling.Corner
