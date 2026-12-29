import Mathlib.Data.Int.ModEq

/-! The two enumerations of the records in §5, before the seven repeats.
Nonzero ordinary fibers 3,...,8 and 9,...,14 are assigned the two parities.
Only the equal sizes of these two lists matter. -/
namespace PlanarTiling.Slots

def Bound (x n : ℤ) := 0 ≤ x ∧ x < n

def Right (e l b w : ℤ) :=
  Bound e 2 ∧ Bound l 7 ∧ Bound b 15 ∧ Bound w 15 ∧ (l ≠ 0 ∨ w ≠ 0)

def Allowed (e z : ℤ) :=
  Bound e 2 ∧ (z = 0 ∨ z = 2-e ∨ (3+6*e ≤ z ∧ z ≤ 8+6*e))

def Left (e z i : ℤ) :=
  Allowed e z ∧ ((z = 0 ∧ Bound i 90) ∨ (z ≠ 0 ∧ Bound i 210))

def Plan (e l b w z i : ℤ) :=
  Right e l b w ∧ (
    (l > 0 ∧ b < 14 ∧ z = 2+6*e+l ∧ i = 15*b+w) ∨
    (l > 0 ∧ b = 14 ∧ z = 2-e ∧ i = 15*(l-1)+w) ∨
    (l = 0 ∧ 3 ≤ b ∧ 5 ≤ w ∧ z = 2-e ∧ i = 90+10*(b-3)+w-5) ∨
    (l = 0 ∧ b < 3 ∧ z = 0 ∧ i = 14*b+w-1) ∨
    (l = 0 ∧ 3 ≤ b ∧ w < 5 ∧ z = 0 ∧ i = 42+4*(b-3)+w-1))

variable {e l b w z i : ℤ}

theorem Plan.left (h : Plan e l b w z i) : Left e z i := by
  unfold Plan Right Bound at h
  unfold Left Allowed Bound
  omega

theorem Plan.uniqueLeft {l' b' w' : ℤ} (h : Plan e l b w z i)
    (h' : Plan e l' b' w' z i) : l = l' ∧ b = b' ∧ w = w' := by
  unfold Plan Right Bound at h h'
  omega

theorem Plan.uniqueRight {z' i' : ℤ} (h : Plan e l b w z i)
    (h' : Plan e l b w z' i') : z = z' ∧ i = i' := by
  unfold Plan Right Bound at h h'
  omega

theorem Right.plan (h : Right e l b w) : ∃ z i, Plan e l b w z i := by
  unfold Right Bound at h
  unfold Plan
  by_cases hl : l > 0
  · by_cases hb : b < 14
    · exact ⟨_,_,h,Or.inl ⟨hl,hb,rfl,rfl⟩⟩
    · exact ⟨_,_,h,Or.inr (Or.inl ⟨hl,by omega,rfl,rfl⟩)⟩
  · have he : l = 0 := by omega
    by_cases hb : b < 3
    · exact ⟨_,_,h,Or.inr (Or.inr (Or.inr (Or.inl ⟨he,hb,rfl,rfl⟩)))⟩
    · by_cases hw : w < 5
      · exact ⟨_,_,h,Or.inr (Or.inr (Or.inr (Or.inr ⟨he,by omega,hw,rfl,rfl⟩)))⟩
      · exact ⟨_,_,h,Or.inr (Or.inr (Or.inl ⟨he,by omega,by omega,rfl,rfl⟩))⟩

set_option maxHeartbeats 800000 in
theorem Left.plan (h : Left e z i) : ∃ l b w, Plan e l b w z i := by
  unfold Left Allowed Bound at h
  unfold Plan Right Bound
  by_cases hz : z = 0
  · by_cases hi : i < 42
    · refine ⟨0,i/14,i%14+1,by omega,Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩; omega
    · refine ⟨0,3+(i-42)/4,(i-42)%4+1,by omega,Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩; omega
  · by_cases hd : z = 2-e
    · by_cases hi : i < 90
      · refine ⟨i/15+1,14,i%15,by omega,Or.inr (Or.inl ?_)⟩; omega
      · refine ⟨0,3+(i-90)/10,(i-90)%10+5,by omega,Or.inr (Or.inr (Or.inl ?_))⟩; omega
    · refine ⟨z-2-6*e,i/15,i%15,by omega,Or.inl ?_⟩; omega

end PlanarTiling.Slots
