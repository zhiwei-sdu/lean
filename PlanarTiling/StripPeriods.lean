import PlanarTiling.LatticeTarget

/-! The allowed group for Lemma 12.1 is Tℤ × ℝ. From two
independent periods in this group one obtains a positive vertical
period and another with a positive integral horizontal step. -/
noncomputable section
namespace PlanarTiling.Shift
open Function Set

def stripGroup (T : ℝ) : AddSubgroup Plane :=
  (AddSubgroup.zmultiples T).comap (AddMonoidHom.fst ℝ ℝ)

def strip (U : Set ℝ) : Region := {x | x.1 ∈ U}

def finiteAbscissae (A : Region) (T : ℝ) : Prop :=
  ∃ R : Set ℝ, R.Finite ∧ ∀ x ∈ A, ∃ r ∈ R, ∃ n : ℤ, x.1 = r+n*T

variable {A : Region} {T : ℝ} {f : Config} {u : Plane}

theorem strip_mem : u ∈ stripGroup T ↔ ∃ n : ℤ, u.1 = n*T := by
  change u.1 ∈ AddSubgroup.zmultiples T ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  exact exists_congr fun _ => by rw [zsmul_eq_mul,eq_comm]

theorem strip_vertical (t : ℝ) : (0,t) ∈ stripGroup T :=
  strip_mem.mpr ⟨0,by simp⟩

theorem strip_residues (h : finiteAbscissae A T) : Residues (stripGroup T) A := by
  obtain ⟨R,hR,he⟩ := h
  refine ⟨_,hR.image (fun r => (r,(0:ℝ))),fun x hx => ?_⟩
  obtain ⟨r,hr,n,hn⟩ := he x hx
  exact ⟨_,mem_image_of_mem _ hr,strip_mem.mpr ⟨n,by rw [Prod.fst_sub,hn,add_sub_cancel_left]⟩⟩

theorem strip_target {U : Set ℝ} (h : ∀ x, x ∈ U ↔ x+T ∈ U) :
    TargetPeriods (stripGroup T) (lamp (strip U)) := by
  classical
  have hp : Periodic (fun x => x ∈ U) T := fun x => propext (h x).symm
  intro a ha x
  obtain ⟨n,hn⟩ := strip_mem.mp ha
  have hz : x.1+a.1 ∈ U ↔ x.1 ∈ U := by
    rw [hn,← zsmul_eq_mul]
    exact iff_of_eq (hp.zsmul n _)
  simp only [lamp,strip,mem_setOf_eq,Prod.fst_add,hz]

theorem positive_side (hu : u ∈ stripGroup T) (hp : Invariant f u) (hx : u.1 ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : ℝ, Invariant f ((n:ℝ)*T,s) := by
  obtain ⟨n,hn⟩ := strip_mem.mp hu
  have he : n ≠ 0 := fun e => hx (by rw [hn,e]; simp)
  refine ⟨n.natAbs,Int.natAbs_pos.mpr he,?_⟩
  rcases lt_or_ge n 0 with h|h
  · refine ⟨-u.2,?_⟩
    convert hp.neg using 1
    apply Prod.ext
    · simp only [Prod.fst_neg,hn,← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,
        abs_of_neg h,Int.cast_neg,neg_mul]
    · rfl
  · refine ⟨u.2,?_⟩
    convert hp using 1
    apply Prod.ext
    · simp only [hn,← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,abs_of_nonneg h]
    · rfl

theorem strip_periods (h : FullIn (stripGroup T) f) :
    ∃ t : ℝ, 0 < t ∧ Invariant f (0,t) ∧
      ∃ n : ℕ, 0 < n ∧ ∃ s : ℝ, Invariant f ((n:ℝ)*T,s) := by
  obtain ⟨u,hu,v,hv,hd,h1,h2⟩ := h
  have hs : ∃ n : ℕ, 0 < n ∧ ∃ s : ℝ, Invariant f ((n:ℝ)*T,s) := by
    by_cases he : u.1 = 0
    · exact positive_side hv h2 (fun hz => hd (by simp [det,he,hz]))
    exact positive_side hu h1 he
  obtain ⟨a,ha⟩ := strip_mem.mp hu
  obtain ⟨b,hb⟩ := strip_mem.mp hv
  let t := (a:ℝ)*v.2 - (b:ℝ)*u.2
  have ht : det u v = T*t := by unfold det t; rw [ha,hb]; ring
  have hn : t ≠ 0 := fun he => hd (by rw [ht,he,mul_zero])
  have he : a • v + -(b • u) = (0,t) := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_neg,Prod.smul_fst,ha,hb]
      simp only [zsmul_eq_mul]
      ring
    · simp only [Prod.snd_add,Prod.snd_neg,Prod.smul_snd]
      simp only [zsmul_eq_mul,t,sub_eq_add_neg]
  have hp := (h2.zsmul a).add (h1.zsmul b).neg
  rw [he] at hp
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · exact ⟨-t,neg_pos.mpr hneg,by simpa using hp.neg,hs⟩
  exact ⟨t,hpos,hp,hs⟩

end PlanarTiling.Shift
