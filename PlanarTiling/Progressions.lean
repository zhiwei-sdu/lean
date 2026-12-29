import PlanarTiling.Directional

/-! Two full progressions inside a set of finite local complexity. In
the parallel case their steps have a common nonzero multiple. Otherwise
a single bounded window determines all their relative positions. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function
open scoped Pointwise
variable {S : Region} {x y u v : Plane}

theorem common_multiple (hl : FLC S) (hx : line x u ⊆ S) (hy : line y v ⊆ S)
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : det u v = 0) :
    ∃ (w : Plane) (a b : ℤ), w ≠ 0 ∧ a • u = w ∧ b • v = w := by
  obtain ⟨c,hc⟩ := parallel hu hd
  let e := fun t : ℝ => x-y-t • u
  let g := fun n : ℤ => x + ⌊(n:ℝ)*c⌋ • u - (y+n • v)
  have he : Continuous e := continuous_const.sub (continuous_id.smul continuous_const)
  have hf := hl _ ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image he).isBounded
  have hm : MapsTo g univ ((S - S) ∩ e '' Icc 0 1) := by
    intro n _
    refine ⟨sub_mem_sub (hx ⟨_,rfl⟩) (hy ⟨_,rfl⟩),Int.fract ((n:ℝ)*c),
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩
    unfold e g
    rw [Int.fract,sub_smul,mul_smul,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,hc]
    abel
  obtain ⟨m,_,n,_,hmn,eq⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo hm hf
  refine ⟨(m-n) • v,⌊(m:ℝ)*c⌋-⌊(n:ℝ)*c⌋,m-n,
    smul_ne_zero (sub_ne_zero.mpr hmn) hv,?_,rfl⟩
  unfold g at eq
  rw [sub_zsmul,sub_zsmul]
  apply sub_eq_zero.mp
  have h := sub_eq_zero.mpr eq
  rw [← h]
  abel

def linesAt (S : Region) (u : Plane) : Region := {x | line x u ⊆ S}

theorem lines_period (S : Region) (u : Plane) : Period (linesAt S u) u := by
  intro x
  constructor
  · intro hx
    rintro y ⟨n,rfl⟩
    exact hx ⟨1+n,by rw [add_zsmul,one_zsmul,add_assoc]⟩
  · intro hx
    rintro y ⟨n,rfl⟩
    exact hx ⟨n-1,by rw [sub_zsmul,one_zsmul]; abel⟩

theorem strips_subset (S : Region) (u : Plane) : linesAt S u ⊆ S :=
  fun _ h => h ⟨0,by simp⟩

def CosetCover (S : Region) (u v : Plane) : Prop :=
  ∃ T : Region, T.Finite ∧ ∀ x ∈ S, ∃ t ∈ T, x-t ∈ lattice u v

theorem line_cover (hl : FLC S) (hy : line y v ⊆ S) (hd : det u v ≠ 0) :
    CosetCover (linesAt S u) u v := by
  let R := linesAt S u - linesAt S v
  have hr : R ⊆ S - S := sub_subset_sub (strips_subset _ _) (strips_subset _ _)
  have hu : Period R u := by
    intro x
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨a+u,(lines_period _ _ a).mp ha,b,hb,by change a+u-b = a-b+u; abel⟩
    · rintro ⟨a,ha,b,hb,eq⟩
      exact ⟨a+ -u,((lines_period _ _).neg a).mp ha,b,hb,by change a+ -u-b = x; change a-b = x+u at eq; apply add_right_cancel (b := u); rw [← eq]; abel⟩
  have hv : Period R v := by
    intro x
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨a,ha,b+ -v,((lines_period _ _).neg b).mp hb,by change a-(b+ -v) = a-b+v; abel⟩
    · rintro ⟨a,ha,b,hb,eq⟩
      refine ⟨a,ha,b+v,(lines_period _ _ b).mp hb,?_⟩
      change a-(b+v) = x
      change a-b = x+v at eq
      rw [sub_add_eq_sub_sub,eq,add_sub_cancel_right]
  have hf := (LocFinite.mono hl hr) _ (domain_bdd u v)
  refine ⟨_,hf.image (fun x => x+y),?_⟩
  intro x hx
  obtain ⟨a,ha,m,n,e⟩ := domain_rep hd hu hv (show x-y ∈ R from sub_mem_sub hx hy)
  refine ⟨a+y,⟨a,ha,rfl⟩,m,n,?_⟩
  rw [sub_add_eq_sub_sub,sub_right_comm]
  rw [← e]
  abel

end PlanarTiling.Shift
