import PlanarTiling.CompareLattices

/-! Clearing the finitely many denominators keeps all steps inside
one full-rank lattice. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Corner
variable {u w : Plane} {v : Plane → Plane} {s : Finset Plane} {f : Config}

theorem clear_steps (hd : det u w ≠ 0)
    (h : ∀ i ∈ s, ∃ k : ℤ, k ≠ 0 ∧ k • v i ∈ lattice u w) :
    ∃ U V, det U V ≠ 0 ∧ ∀ i ∈ s, v i ∈ lattice U V := by
  classical
  choose! a ha he using h
  let N := ∏ i ∈ s, a i
  have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr ha
  have hN : (N:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  let r := (N:ℝ)⁻¹
  refine ⟨r • u,r • w,?_,?_⟩
  · have hr := inv_ne_zero hN
    have eq : det (r • u) (r • w) = r*r*det u w := by
      simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero hr hr) hd
  intro i hi
  have hm : N • v i ∈ lattice u w := by
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem a hi
    change N = a i * b at hb
    rw [hb,mul_comm,mul_smul]
    exact (spanL u w).zsmul_mem (he i hi) b
  obtain ⟨m,n,eq⟩ := hm
  refine ⟨m,n,?_⟩
  have e := congrArg (r • ·) eq
  change r • N • v i = r • (m • u + n • w) at e
  rw [← Int.cast_smul_eq_zsmul ℝ N,smul_smul,show r*(N:ℝ) = 1 from inv_mul_cancel₀ hN,
    one_smul,smul_add,smul_comm r m,smul_comm r n] at e
  exact e

def WideFactors (f : Config) (s : Finset Plane) (v : Plane → Plane) : Prop :=
  ∀ i ∈ s, Wide (support (piece f (s.erase i) v))

theorem Shortest.lattice_steps (h : Shortest f s v) (hb : Limited f)
    (hl : FLC (support f)) (hw : WideFactors f s v)
    {i j : Plane} (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    ∃ U V, det U V ≠ 0 ∧ ∀ k ∈ s, v k ∈ lattice U V := by
  apply clear_steps (h.independent hb hl hi hj hne)
  intro k hk
  by_cases he : k = i
  · exact ⟨1,one_ne_zero,by rw [he,one_zsmul]; exact lat_first _ _⟩
  exact compare_covers (hw i hi _ (h.nz _ hi))
    ((h.cover hb hl hi hj hne).mono (h.on_lines hi))
    ((h.cover hb hl hi hk he).mono (h.on_lines hi))

end PlanarTiling.Shift
