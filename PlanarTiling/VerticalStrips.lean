import PlanarTiling.Rates

/-! Separate shear classes give mutually disjoint strips under every
vertical translation. No assumption on the original choice of offsets. -/
noncomputable section
namespace PlanarTiling.Rates
open Set MeasureTheory Filter Metric Topology

def steps (r : ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ a b : ℤ, x = a + (b:ℝ) * r}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩

theorem steps_dense {r : ℝ} (hr : ∀ q : ℚ, r ≠ (q:ℝ)) :
    Dense (steps r : Set ℝ) := by
  apply AddSubgroup.dense_iff_ne_zmultiples.mpr
  intro t he
  have h1 : (1:ℝ) ∈ steps r := ⟨1,0,by simp⟩
  have h2 : r ∈ steps r := ⟨0,1,by simp⟩
  rw [he,AddSubgroup.mem_zmultiples_iff] at h1 h2
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  rw [zsmul_eq_mul] at ha hb
  have hn : (a:ℝ) ≠ 0 := by intro h; simp [h] at ha
  apply hr ((b:ℚ)/a)
  push_cast
  rw [eq_div_iff hn,← hb,mul_assoc,mul_comm t,ha,mul_one]

variable {I : Type} {B : Rates I} {D : I → Type} {d : ∀ i, D i → Plane} {Ω : Region}

theorem distinct_strips (h : B.Select d Ω) {i j : I} (hne : i ≠ j) :
    ∀ᵐ x ∂volume, ¬(x ∈ B.strip d Ω i ∧ x ∈ B.strip d Ω j) := by
  filter_upwards [h] with x hx
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact hne (congrArg Sigma.fst (hx.unique (y₁ := ⟨i,a⟩) (y₂ := ⟨j,b⟩) ha hb))

theorem aligned_strips (h : B.Select d Ω) {i j : I} (hne : i ≠ j) {t : ℝ}
    (ht : t ∈ steps (B.s i - B.s j)) :
    ∀ᵐ x ∂volume, ¬(x ∈ B.strip d Ω i ∧ x-t • B.u ∈ B.strip d Ω j) := by
  obtain ⟨a,b,rfl⟩ := ht
  let u := B.node i (a,b)
  let v := B.node j (0,b)
  have he : ((a:ℝ) + (b:ℝ)*(B.s i - B.s j)) • B.u = u-v := by
    simp only [u,v,node,Rates.v,zero_smul,zero_add,smul_add,add_smul,mul_smul,
      sub_smul,Int.cast_smul_eq_zsmul,smul_sub]
    abel
  filter_upwards [(plane_translate u).quasiMeasurePreserving.ae (distinct_strips h hne)]
    with x hx hy
  apply hx
  refine ⟨(B.strip_mem d Ω i x (a,b)).mpr hy.1,?_⟩
  have hj := hy.2
  rw [he,show x-(u-v) = x-u- -v by abel] at hj
  apply (B.strip_mem d Ω j (x-u- -v) (0,b)).mpr at hj
  simpa only [show B.node j (0,b) = v from rfl,sub_neg_eq_add,add_sub_cancel_right] using hj

theorem separated_strips [∀ i, Fintype (D i)] (hm : NullMeasurableSet Ω volume)
    (h : B.Select d Ω) {i j : I} (hne : i ≠ j) (t : ℝ) :
    ∀ᵐ x ∂volume, ¬(x ∈ B.strip d Ω i ∧ x-t • B.u ∈ B.strip d Ω j) := by
  let U := (steps (B.s i - B.s j) : Set ℝ)
  have hd : Dense U := steps_dense (B.apart i j hne)
  let l := 𝓝[U] t
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd t)
  let E := fun b : Bool => if b then B.strip d Ω j else B.strip d Ω i
  let a := fun (r : ℝ) (b : Bool) => if b then r • B.u else 0
  let P := fun q : Set Bool => ¬(false ∈ q ∧ true ∈ q)
  have he (b) : NullMeasurableSet (E b) volume := by
    cases b <;> exact B.strip_meas d hm _
  have ht (b) : Tendsto (fun r => a r b) l (𝓝 (a t b)) := by
    cases b
    · exact tendsto_const_nhds
    · exact (show Tendsto (fun x : ℝ => x) l (𝓝 t) from nhdsWithin_le_nhds).smul tendsto_const_nhds
  apply local_to_global
  intro n
  have hw : ∀ᶠ r in l, ∀ᵐ x ∂volume, x ∈ ball (0:Plane) (n:ℝ) → P (pattern E (a r) x) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [aligned_strips h hne hr] with x hx _
    simpa [P,E,a,pattern] using hx
  have hz := finite_law plane_translate he isOpen_ball.nullMeasurableSet
    isBounded_ball.measure_lt_top.ne ht P hw
  simpa [P,E,a,pattern] using hz

theorem invariant_strips [Fintype I] [∀ i, Fintype (D i)] (hm : NullMeasurableSet Ω volume)
    (h : B.Select d Ω) (t : ℝ) :
    ∀ᵐ x ∂volume, ∀ i, x ∈ B.strip d Ω i ↔ x-t • B.u ∈ B.strip d Ω i := by
  have hs : ∀ᵐ x ∂volume, ∀ i j, i ≠ j →
      ¬(x ∈ B.strip d Ω i ∧ x-t • B.u ∈ B.strip d Ω j) := by
    simp only [ae_all_iff]
    exact fun _ _ he => separated_strips hm h he t
  filter_upwards [h,(plane_translate (t • B.u)).quasiMeasurePreserving.ae h,hs] with x hx hy hs'
  intro i
  constructor
  · intro hi
    obtain ⟨⟨j,k⟩,hk,_⟩ := hy
    have hj : x-t • B.u ∈ B.strip d Ω j := ⟨k,hk⟩
    by_cases e : i = j
    · exact e.symm ▸ hj
    · exact (hs' i j e ⟨hi,hj⟩).elim
  · intro hi
    obtain ⟨⟨j,k⟩,hk,_⟩ := hx
    have hj : x ∈ B.strip d Ω j := ⟨k,hk⟩
    by_cases e : j = i
    · exact e ▸ hj
    · exact (hs' j i e ⟨hj,hi⟩).elim

end PlanarTiling.Rates
