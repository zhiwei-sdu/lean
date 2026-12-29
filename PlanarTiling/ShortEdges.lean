import PlanarTiling.Recurrence

/-! A graph criterion for finite local complexity. For a fixed
covering radius R only the displacement labels on edges shorter than
3R need to be examined. Distances use the max norm on pairs. -/
noncomputable section
namespace PlanarTiling
open Set Metric Relation
open scoped Pointwise

def Near (S : Region) (r : ℝ) (x y : Plane) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ dist x y < r

def edgeLabels (S : Region) (r : ℝ) : Region :=
  {v | ∃ x y, Near S r x y ∧ v = x-y}

def Net (S : Region) (R : ℝ) : Prop := ∀ x, ∃ y ∈ S, dist x y < R

variable {S : Region} {R : ℝ}

theorem Net.step (h : Net S R) (hr : 0 < R) (x y : Plane) (hd : 3*R ≤ dist x y) :
    ∃ z ∈ S, x ≠ z ∧ dist x z < 3*R ∧ dist z y < dist x y - R := by
  have hd' : 0 < dist x y := by linarith
  let t := 2*R / dist x y
  let p := t • (y-x) + x
  have ht : 0 ≤ t := (div_pos (by positivity) hd').le
  have ht' : t ≤ 1 := (div_le_one hd').mpr (by linarith)
  have he : t * dist x y = 2*R := div_mul_cancel₀ _ hd'.ne'
  have h1 : dist x p = 2*R := by
    unfold p
    rw [dist_comm,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht,← dist_eq_norm,dist_comm y]
    exact he
  have h2 : dist y p = dist x y - 2*R := by
    have ep : y-p = (1-t) • (y-x) := by
      unfold p
      rw [sub_smul,one_smul]
      abel
    rw [dist_eq_norm,ep,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'),
      ← dist_eq_norm,dist_comm y]
    linarith
  obtain ⟨z,hz,hp⟩ := h p
  refine ⟨z,hz,?_,by linarith [dist_triangle x p z],?_⟩
  · intro e
    subst z
    linarith [dist_comm x p]
  · linarith [dist_triangle y p z,dist_comm z y]

theorem Net.connected (h : Net S R) (hr : 0 < R) {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    ReflTransGen (Near S (3*R)) x y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x y/R)
  have hd := (div_lt_iff₀ hr).mp hn
  clear hn
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero,zero_mul] at hd; exact (dist_nonneg.not_gt hd).elim
  | succ n ih =>
    by_cases e : x = y
    · subst y
      exact .refl
    rcases lt_or_ge (dist x y) (3*R) with ht|ht
    · exact .single ⟨hx,hy,e,ht⟩
    obtain ⟨z,hz,he,h1,h2⟩ := h.step hr x y ht
    rw [Nat.cast_succ,add_mul,one_mul] at hd
    exact .head ⟨hx,hz,he,h1⟩ (ih hz (by linarith))

theorem local_edges (h : FLC S) (r : ℝ) : (edgeLabels S r).Finite := by
  apply (h (ball 0 r) isBounded_ball).subset
  rintro _ ⟨x,y,⟨hx,hy,_,hd⟩,rfl⟩
  exact ⟨sub_mem_sub hx hy,by rwa [mem_ball,dist_zero_right,← dist_eq_norm]⟩

theorem Net.flc_of_edges (h : Net S R) (hr : 0 < R) (hf : (edgeLabels S (3*R)).Finite) :
    FLC S := by
  have he (n : ℕ) : ((S-S) ∩ ball (0:Plane) (n*R)).Finite := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply ((hf.insert 0).union (hf.add ih)).subset
      rintro _ ⟨⟨x,hx,y,hy,rfl⟩,hd⟩
      change x-y ∈ ball (0:Plane) ((↑(n+1:ℕ):ℝ)*R) at hd
      rw [mem_ball,dist_zero_right,← dist_eq_norm,Nat.cast_succ,add_mul,one_mul] at hd
      by_cases e : x = y
      · exact Or.inl (Or.inl (sub_eq_zero.mpr e))
      rcases lt_or_ge (dist x y) (3*R) with ht|ht
      · exact Or.inl (Or.inr ⟨x,y,⟨hx,hy,e,ht⟩,rfl⟩)
      obtain ⟨z,hz,he,h1,h2⟩ := h.step hr x y ht
      refine Or.inr ⟨x-z,⟨x,z,⟨hx,hz,he,h1⟩,rfl⟩,z-y,⟨sub_mem_sub hz hy,?_⟩,sub_add_sub_cancel _ _ _⟩
      rw [mem_ball,dist_zero_right,← dist_eq_norm]
      linarith
  intro W hw
  obtain ⟨r,hW⟩ := (isBounded_iff_subset_ball (0:Plane)).mp hw
  obtain ⟨n,hn⟩ := exists_nat_gt (r/R)
  exact (he n).subset (inter_subset_inter_right _ (hW.trans
    (ball_subset_ball ((div_lt_iff₀ hr).mp hn).le)))

end PlanarTiling
