import PlanarTiling.MeanDecomposition

/-! For one chosen direction replace the other steps by signed
multiples congruent to the same d modulo that direction. First
establish the period of the integer product. Only then take its mean. -/
noncomputable section
namespace PlanarTiling.Average
open Set Function Shift
variable {s : Finset Plane} {v w : Plane → Plane} {B : Config} {i d u : Plane}

theorem piece_dilate (hz : Shift.piece B s v = 0)
    (hw : ∀ j ∈ s, ∃ a : ℤ, w j = a • v j) : Shift.piece B s w = 0 := by
  induction s using Finset.induction_on generalizing B with
  | empty => rwa [piece_empty] at *
  | @insert j s hj ih =>
    obtain ⟨a,ha⟩ := hw j (Finset.mem_insert_self _ _)
    rw [piece_insert B v hj,← invariant_iff] at hz
    rw [piece_insert B w hj,Shift.piece,act_swap]
    apply ih _ (fun t ht => hw t (Finset.mem_insert_of_mem ht))
    rw [Shift.piece,act_swap,ha]
    exact invariant_iff.mp (hz.zsmul a)

theorem piece_dilate_inv (hi : i ∈ s) (hz : Shift.piece B s v = 0)
    (hw : ∀ j ∈ s.erase i, ∃ a : ℤ, w j = a • v j) :
    Invariant (Shift.piece B (s.erase i) w) (v i) := by
  rw [invariant_iff,Shift.piece,act_swap]
  apply piece_dilate _ hw
  rw [Shift.piece,act_swap]
  exact (piece_erase B v hi).trans hz

structure Aligned (s : Finset Plane) (v w : Plane → Plane) (u d : Plane) : Prop where
  mult : ∀ j ∈ s, ∃ a : ℤ, w j = a • v j
  same : ∀ j ∈ s, ∃ b : ℤ, w j = d + b • u

theorem Shared.align (hd : Shared s v d) (hi : i ∈ s) :
    ∃ w, Aligned (s.erase i) v w (v i) d := by
  have hh (j : Plane) (hj : j ∈ s.erase i) : ∃ a b : ℤ, a • v j = d + b • v i := by
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨a,b,he⟩ := hd i hi j hj' hne
    exact ⟨b,-a,by rw [he,neg_zsmul]; abel⟩
  choose! a b hab using hh
  exact ⟨fun j => a j • v j,fun j _ => ⟨_,rfl⟩,fun j hj => ⟨_,hab j hj⟩⟩

theorem Aligned.mul (h : Aligned s v w u d) (k : ℤ) :
    Aligned s v (fun j => k • w j) u (k • d) := by
  constructor
  · intro j hj
    obtain ⟨a,ha⟩ := h.mult j hj
    exact ⟨k*a,by rw [ha,mul_smul]⟩
  · intro j hj
    obtain ⟨a,ha⟩ := h.same j hj
    exact ⟨k*a,by rw [ha,smul_add,mul_smul]⟩

theorem fall_keep {f : Weight} (hf : Periodic f u) (d : Plane) : Periodic (fall d f) u :=
  fun x => by rw [fall,add_right_comm x u,hf _,hf _]; rfl

theorem fall_iter_keep {f : Weight} (hf : Periodic f u) (d : Plane) (k : ℕ) :
    Periodic ((fall d)^[k] f) u := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [iterate_succ_apply']; exact fall_keep ih _

theorem Aligned.evaluate (h : Aligned s v w u d) {f : Weight} (hf : Periodic f u) :
    product s w f = (fall d)^[s.card] f := by
  induction s using Finset.induction_on with
  | empty => rw [product_empty,Finset.card_empty,iterate_zero_apply]
  | @insert j s hj ih =>
    have hs : Aligned s v w u d :=
      ⟨fun t ht => h.mult t (Finset.mem_insert_of_mem ht),
        fun t ht => h.same t (Finset.mem_insert_of_mem ht)⟩
    obtain ⟨b,hb⟩ := h.same j (Finset.mem_insert_self _ _)
    rw [product_insert hj,ih hs,Finset.card_insert_of_notMem hj,iterate_succ_apply',hb]
    funext x
    rw [fall,← add_assoc,(fall_iter_keep hf _ _).zsmul b _]
    rfl

theorem Aligned.identity (h : Aligned (s.erase i) v w (v i) d) (hi : i ∈ s)
    (hz : Shift.piece B s v = 0) (hb : Limited B) :
    (fall d)^[(s.erase i).card] (project (v i) (realOf B)) =
      realOf (Shift.piece B (s.erase i) w) := by
  rw [← h.evaluate (project_period (Bdd.realOf hb) _),← project_product (Bdd.realOf hb),
    product_integer]
  exact project_fixed (real_period (piece_dilate_inv hi hz h.mult))

end PlanarTiling.Average
