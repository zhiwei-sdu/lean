import PlanarTiling.FillingDirections

/-! At a given site at most one summand varies along the chosen
step. Independent sampling along the rows preserves binary values. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Shift

variable {d : Plane} {C : Board} {s : Finset Plane} {v : Plane → Plane}
    {b : Weight} {H : Plane → Weight} {i x : Plane} {n : ℤ}

def changes (d : Plane) (H : Plane → Weight) (x i : Plane) : Prop :=
  ∃ m : ℤ, H i (x+m • d) ≠ H i x

theorem Filling.unique (F : Filling C s v d b H) (h : ∀ i ∈ s, Follows d b (H i))
    (hi : i ∈ s) (hn : H i (x+n • d) ≠ H i x) :
    ∀ j ∈ s, changes d H x j → j = i := by
  classical
  let t := s.filter (changes d H x)
  let a := b (x+n • d) - b x
  have ha : a ≠ 0 := by
    unfold a
    rw [(h i hi).line hn n,h i hi x n hn]
    exact sub_ne_zero.mpr hn
  have ht : i ∈ t := Finset.mem_filter.mpr ⟨hi,n,hn⟩
  have he : a = t.card • a := by
    calc
      a = ∑ j ∈ s, (H j (x+n • d)-H j x) := F.variation _ (F.shared.zsmul n) x
      _ = ∑ j ∈ t, a := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        split
        · rename_i hchg
          obtain ⟨k,hk⟩ := hchg
          unfold a
          rw [(h j hj).line hk n,h j hj _ _ hk]
        · rename_i hh
          rw [sub_eq_zero]
          exact Classical.byContradiction (fun e => hh ⟨n,e⟩)
      _ = t.card • a := Finset.sum_const _
  have hcard : t.card = 1 := by
    rw [nsmul_eq_mul] at he
    have h1 : (t.card:ℝ) = 1 := mul_right_cancel₀ ha (he.symm.trans (one_mul a).symm)
    exact_mod_cast h1
  intro j hj hchg
  exact Finset.card_le_one.mp hcard.le j (Finset.mem_filter.mpr ⟨hj,hchg⟩ : j ∈ t) i ht

theorem Filling.bit_sample (F : Filling C s v d b H) (h : ∀ i ∈ s, Follows d b (H i))
    (x : Plane) (r : Plane → ℤ) :
    Bit (b x + ∑ i ∈ s, (H i (x+r i • d)-H i x)) := by
  by_cases he : ∃ i ∈ s, H i (x+r i • d) ≠ H i x
  · obtain ⟨i,hi,hn⟩ := he
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [← (h i hi).line hn (r i),← h i hi _ _ hn,add_sub_cancel]
      exact F.binary _
    intro j hj hne
    exact sub_eq_zero.mpr (Classical.byContradiction fun hh =>
      hne (F.unique h hi hn j hj ⟨r j,hh⟩))
  push Not at he
  rw [Finset.sum_eq_zero (fun i hi => sub_eq_zero.mpr (he i hi)),add_zero]
  exact F.binary _

end PlanarTiling.Average
