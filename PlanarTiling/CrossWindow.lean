import PlanarTiling.StripCount

/-! Matching two copies may change the integer level by the column
number. Boundedness of the tile bounds these changes uniformly in height. -/
noncomputable section
namespace PlanarTiling.Rates
open Set MeasureTheory Filter
variable {I : Type} (B : Rates I) {D : I → Type} (d : ∀ i, D i → Plane) {Ω : Region}

def abscissa : Plane →+ ℝ where
  toFun x := det B.u x / det B.u B.w
  map_zero' := by simp [det]
  map_add' x y := by simp only [det,Prod.fst_add,Prod.snd_add]; ring

theorem abscissa_continuous : Continuous B.abscissa := by
  change Continuous fun x : Plane => (B.u.1*x.2-B.u.2*x.1) / det B.u B.w
  exact ((continuous_const.mul continuous_snd).sub
    (continuous_const.mul continuous_fst)).div_const _

theorem abscissa_u : B.abscissa B.u = 0 := by
  change det B.u B.u / _ = _
  simp [det,mul_comm]

theorem abscissa_v (i : I) : B.abscissa (B.v i) = 1 := by
  change det B.u (B.v i) / _ = _
  apply (div_eq_iff B.hd).mpr
  simp only [v,det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem abscissa_node (i : I) (q : ℤ × ℤ) : B.abscissa (B.node i q) = q.2 := by
  simp only [node,map_add,map_zsmul,abscissa_u,abscissa_v,smul_zero,zero_add]
  rw [zsmul_eq_mul,mul_one]

theorem level_bound [∀ i, Fintype (D i)] (hb : Bornology.IsBounded Ω) (x : Plane) (i j : I) :
    ∃ r : ℕ, ∀ (a : D i) (b : D j) (k : ℤ) (z : ℤ × ℤ),
      x - d i a - k • (B.v j-B.v i) - B.points d (⟨j,b⟩,z) ∈ Ω →
        -(r:ℤ) ≤ z.2 ∧ z.2 ≤ r := by
  obtain ⟨M,hM⟩ := hb.isCompact_closure.bddAbove_image B.abscissa_continuous.abs.continuousOn
  have h : ∀ᶠ r : ℕ in atTop, ∀ (a : D i) (b : D j),
      |B.abscissa (x-d i a-d j b)| + M < (r:ℝ) := by
    simp only [eventually_all]
    intro a b
    obtain ⟨n,hn⟩ := exists_nat_gt (|B.abscissa (x-d i a-d j b)| + M)
    filter_upwards [eventually_ge_atTop n] with m hm using hn.trans_le (by exact_mod_cast hm)
  obtain ⟨r,hr⟩ := h.exists
  refine ⟨r,?_⟩
  intro a b k z hz
  have h1 := hM ⟨_,subset_closure hz,rfl⟩
  have h2 := hr a b
  simp only [points,map_sub,map_add,map_zsmul,abscissa_v,sub_self,smul_zero,sub_zero,
    abscissa_node] at h1 h2
  have h3 := abs_le.mp h1
  have h4 := le_abs_self (B.abscissa x-B.abscissa (d i a)-B.abscissa (d j b))
  have h5 := neg_le_abs (B.abscissa x-B.abscissa (d i a)-B.abscissa (d j b))
  have he : -(r:ℝ) ≤ z.2 ∧ (z.2:ℝ) ≤ r := by constructor <;> linarith
  exact_mod_cast he

theorem swap_match (i j : I) (a : D i) (b : D j) (x : Plane) (k : ℤ) (z : ℤ × ℤ) :
    x - d i a - k • (B.v j-B.v i) - B.points d (⟨j,b⟩,z) =
    x - d j b - (k+z.2) • (B.v j-B.v i) - B.points d (⟨i,a⟩,z) := by
  simp only [points,node,add_zsmul,smul_sub]
  abel

end PlanarTiling.Rates
