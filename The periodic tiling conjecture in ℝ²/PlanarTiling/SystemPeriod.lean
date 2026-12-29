import PlanarTiling.SystemMarks

/-! Periodic projection in a prescribed family. The horizontal
residue sets may even vary with the member of the family. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}

open scoped Pointwise
variable {F : Set Region} {D U : Set ℝ} {t h : ℝ}
variable {n : ℕ} {w : Plane → Fin n}

theorem residues_cols (h : Shift.finiteAbscissae A t) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ x ∈ cols A, ∃ d ∈ D, ∃ m : ℤ, x = d + m*t := by
  obtain ⟨D,hD,hd⟩ := h
  exact ⟨D,hD,by rintro _ ⟨a,ha,rfl⟩; exact hd a ha⟩

theorem pull_repeat (hr : Repeats (cols (recenter A p)) t) :
    Repeats (cols A) t := by
  have he (x) : x - p.1 ∈ cols (recenter A p) ↔ x ∈ cols A := by
    rw [cols_recenter]
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact (sub_left_inj.mp hy' : y = x) ▸ hy
    exact fun hx => ⟨_,hx,rfl⟩
  intro x
  rw [← he x,← he (x+t),show x+t-p.1 = x-p.1+t by ring]
  exact hr _

theorem grid_multiple (ht : 0 < t) (hh : 0 < h) (hs : Shift.finiteAbscissae A t)
    (hn : (cols A).Nonempty) (hp : Repeats (cols A) h) :
    ∃ n : ℕ, 0 < n ∧ Repeats (cols A) (n*t) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨D,hD,hd⟩ := residues_cols hs
  choose d hm m he using fun i : ℤ => hd (x+i*h) ((hp.int x i).mp hx)
  have hm' : MapsTo d univ D := fun i _ => hm i
  obtain ⟨i,_,j,_,hne,heq⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo hm' hD
  have he' : ((i-j:ℤ):ℝ)*h = ((m i-m j:ℤ):ℝ)*t := by
    have hi := he i
    rw [heq] at hi
    rw [Int.cast_sub,Int.cast_sub,sub_mul,sub_mul]
    linarith [he j]
  have hu : (m i - m j) ≠ 0 := by
    intro hzero
    rw [hzero,Int.cast_zero,zero_mul] at he'
    exact mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)) hh.ne' he'
  refine ⟨(m i-m j).natAbs,Int.natAbs_pos.mpr hu,?_⟩
  have hr : Repeats (cols A) (((m i-m j:ℤ):ℝ)*t) := by
    rw [← he']
    exact fun y => hp.int y (i-j)
  rw [Int.cast_natAbs,Int.cast_abs,← abs_of_pos ht,← abs_mul]
  rcases le_total 0 (((m i-m j:ℤ):ℝ)*t) with h'|h'
  · rwa [abs_of_nonneg h']
  rw [abs_of_nonpos h']
  exact hr.neg

theorem grid_system_period (ha : Admissible Ω) (ht : 0 < t) (hn : F.Nonempty)
    (hc : ∀ A ∈ F, Covers Ω A) (hl : LimitClosed F) (hF : GridMoves F t)
    (hs : ∀ A ∈ F, Shift.finiteAbscissae A t) :
    ∃ B ∈ F, ∃ n : ℕ, 0 < n ∧ Repeats (cols B) (n*t) := by
  obtain ⟨V,_,hm,hv,_,he⟩ := borel_subtile ha
  obtain ⟨A,hA⟩ := hn
  have h := flc_of_residues ht.ne' (residues_cols (hs A hA))
  obtain ⟨_,⟨B,hB,q,rfl⟩,_,u,hu,hp⟩ := system_periodic hv hm (all_moves hl hF ht)
    (translate_mem hA) ((he A).mpr (hc A hA)) h
  obtain ⟨_,p,⟨hp',_⟩,_⟩ := (hc B hB).2.exists
  exact ⟨B,hB,grid_multiple ht hu (hs B hB) ⟨_,p,hp',rfl⟩ (pull_repeat hp)⟩

end PlanarTiling.Project
