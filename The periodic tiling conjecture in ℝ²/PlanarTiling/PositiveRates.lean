import PlanarTiling.MassColumns

/-! Density is positive on each recurrent column. Positivity
need not be uniform over the projection. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}

theorem light_nonneg (S : Set ℝ) (z : ℝ) : 0 ≤ light S z := by
  unfold light
  split <;> norm_num

theorem charge_hit (hl : LocFinite S) (hz : z ∈ S) (he : z ∈ Ico a b) :
    1 ≤ charge (light S) a b := by
  classical
  let F := finite_charge (w := light S) (by rwa [light_support]) a b
  rw [charge,finsum_eq_sum_of_support_subset _ F.coe_toFinset.ge]
  have h : light S z * spanWeight a b z = 1 := by
    rw [span_eq (he.1.trans he.2.le),if_pos he,light_on hz,one_mul]
  have hz' := F.mem_toFinset.mpr (show z ∈ support (fun x => light S x * spanWeight a b x)
    from h.trans_ne one_ne_zero)
  refine h.ge.trans (Finset.single_le_sum (f := fun y => light S y * spanWeight a b y) ?_ hz')
  intro y _
  change 0 ≤ light S y * spanWeight a b y
  rw [span_eq (he.1.trans he.2.le)]
  split <;> simp [light_nonneg]

theorem density_nat (h : Tame w) (m : ℕ) :
    mean (fun n : ℤ => charge w n (n+(m:ℝ))) = m * density w := by
  induction m with
  | zero => simp only [Nat.cast_zero,add_zero,charge_self,mean_const,zero_mul]
  | succ m ih =>
    let v := fun z => w (z+(m:ℝ))
    have he : (fun n : ℤ => charge w n (n+((m+1:ℕ):ℝ))) =
        fun n : ℤ => charge w n (n+(m:ℝ)) + units v n := by
      funext n
      simp only [v,units,charge_shift, Nat.cast_add,Nat.cast_one]
      rw [charge_add h.1]
      ring_nf
    rw [he,mean_add (h.short _) (h.shift _).units,ih]
    change _ + density v = _
    rw [show density v = density w from h.density_shift _,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem positive_rate (ha : Admissible Ω) (hc : Covers Ω A) (h : ThickColumn A b) :
    0 < rate (realOf (lamp A)) b := by
  obtain ⟨r,hr,hg⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt (2*r)
  have ht := (tame_cover ha hc).row b
  rw [real_lamp] at ht
  have he (n : ℤ) : 1 ≤ charge (light (levels A b)) n (n+(m:ℝ)) := by
    obtain ⟨z,hz,hz'⟩ := hg ((n:ℝ)+r)
    rw [Real.dist_eq,abs_lt] at hz'
    exact charge_hit (level_flc ha hc b).localfinite hz (by rw [mem_Ico]; constructor <;> linarith)
  have h₁ := mean_mono (Bdd.const 1) (ht.short m) he
  rw [mean_const,density_nat ht m] at h₁
  rw [rate,real_lamp]
  exact pos_of_mul_pos_right (lt_of_lt_of_le one_pos h₁) (Nat.cast_nonneg _)

theorem rate_support (ha : Admissible Ω) (hc : Covers Ω A) (h : Recurrent A) :
    support (rate (realOf (lamp A))) = Project.cols A := by
  ext b
  refine ⟨fun hx => ?_,fun hb => (positive_rate ha hc (h.2.2 b hb)).ne'⟩
  by_contra hb
  have he : row (realOf (lamp A)) b = 0 := by
    funext z
    rw [real_lamp,light_off (show z ∉ levels A b from fun hz => hb ⟨(b,z),hz,rfl⟩)]
    rfl
  exact hx (by rw [rate,he,density_zero])

end PlanarTiling.LineMass
