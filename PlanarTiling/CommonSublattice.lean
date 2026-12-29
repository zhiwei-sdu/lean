import PlanarTiling.CompareLattices

/-! A commensurability class is specified by the rational span of a
lattice. We clear denominators simultaneously across a finite family. -/
noncomputable section
namespace PlanarTiling
open Set Corner Shift
open scoped Pointwise

def rationalSpan (L : Region) : Region := {p | ∃ n : ℕ, 0 < n ∧ n • p ∈ L}

theorem into_rationalSpan {p : Plane} {L : Region} (hp : p ∈ L) :
    p ∈ rationalSpan L := ⟨1,one_pos,by simpa⟩

theorem rationalSpan_mono {u v a b : Plane} (hu : u ∈ rationalSpan (lattice a b))
    (hv : v ∈ rationalSpan (lattice a b)) :
    rationalSpan (lattice u v) ⊆ rationalSpan (lattice a b) := by
  rintro p ⟨n,hn,i,j,he⟩
  obtain ⟨c,hc,hcu⟩ := hu
  obtain ⟨d,hd,hdv⟩ := hv
  refine ⟨d*c*n,by positivity,?_⟩
  rw [mul_smul,he,smul_add,smul_comm _ i,smul_comm _ j,mul_smul,mul_comm d c,mul_smul]
  exact (spanL a b).add_mem ((spanL a b).zsmul_mem ((spanL a b).nsmul_mem hcu d) i)
    ((spanL a b).zsmul_mem ((spanL a b).nsmul_mem hdv c) j)

variable {n : ℕ} {u v : Fin n → Plane} {p q : Plane}

theorem clear_lattices (h : ∀ i, p ∈ rationalSpan (lattice (u i) (v i))) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, m • p ∈ lattice (u i) (v i) := by
  unfold rationalSpan at h
  simp only [mem_setOf_eq] at h
  choose r hr hr' using h
  refine ⟨∏ i, r i,Finset.prod_pos fun i _ => hr i,?_⟩
  intro i
  obtain ⟨d,he⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
  rw [he,mul_comm,mul_smul]
  exact (spanL _ _).nsmul_mem (hr' i) d

theorem common_sublattice (hd : det p q ≠ 0)
    (h : ∀ i, rationalSpan (lattice p q) ⊆ rationalSpan (lattice (u i) (v i))) :
    ∃ a b, det a b ≠ 0 ∧ ∀ i, lattice a b ⊆ lattice (u i) (v i) := by
  obtain ⟨c,hc,hm⟩ := clear_lattices fun i => h i (into_rationalSpan (lat_first _ _))
  obtain ⟨d,hh,hn⟩ := clear_lattices fun i => h i (into_rationalSpan (lat_second _ _))
  refine ⟨c • p,d • q,?_,fun i => lat_mono (hm i) (hn i)⟩
  have hdet : det (c • p) (d • q) = c * (d:ℝ) * det p q := by
    simp only [det,Prod.smul_fst,Prod.smul_snd]
    simp only [nsmul_eq_mul]
    ring
  rw [hdet]
  exact mul_ne_zero (by positivity) hd

def cosets {n : ℕ} (a u v : Fin n → Plane) : Region :=
  ⋃ i, (fun x => a i + x) '' lattice (u i) (v i)

theorem cosets_period (a : Fin n → Plane) (hp : ∀ i, p ∈ lattice (u i) (v i)) :
    Period (cosets a u v) p := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,y+p,(spanL _ _).add_mem hy (hp i),(add_assoc _ _ _).symm⟩
  intro hx
  obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,y-p,(spanL _ _).sub_mem hy (hp i),by
    change a i + y = x + p at he
    change a i + (y-p) = x
    rw [← add_sub_assoc,he,add_sub_cancel_right]⟩

theorem full_of_commensurable (a : Fin n → Plane) (hd : det p q ≠ 0)
    (h : ∀ i, rationalSpan (lattice (u i) (v i)) = rationalSpan (lattice p q)) :
    Full (cosets a u v) := by
  obtain ⟨x,y,he,hh⟩ := common_sublattice hd fun i => (h i).symm.subset
  exact ⟨x,y,he,cosets_period a (fun i => hh i (lat_first _ _)),
    cosets_period a (fun i => hh i (lat_second _ _))⟩

end PlanarTiling
