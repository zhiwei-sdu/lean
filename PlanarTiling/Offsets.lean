import PlanarTiling.MatchStrips

/-! Rational offsets in each lattice's own basis. All valid offsets
form a closed set by stability of finite incidence patterns. -/
noncomputable section
namespace PlanarTiling.Rates
open Set MeasureTheory Filter Metric Topology Dilate
variable {I : Type} {D : I → Type} (B : Rates I) {Ω : Region}

abbrev Vector {I : Type} (D : I → Type) := (Label D × Bool) → ℝ

def offset (x : Vector D) (i : I) (j : D i) : Plane :=
  x (⟨i,j⟩,false) • B.u + x (⟨i,j⟩,true) • B.v i

def valid (D : I → Type) (Ω : Region) : Set (Vector D) :=
  {x | Indexed Ω (B.points (B.offset x))}

theorem offset_continuous (i : I) (j : D i) :
    Continuous (fun x : Vector D => B.offset x i j) :=
  ((continuous_apply _).smul continuous_const).add ((continuous_apply _).smul continuous_const)

theorem valid_nonempty (d : ∀ i, D i → Plane) (h : Indexed Ω (B.points d)) :
    (B.valid D Ω).Nonempty := by
  let x := fun q : Label D × Bool =>
    let p := coords B.u (B.v q.1.1) (d q.1.1 q.1.2)
    if q.2 then p.2 else p.1
  have e : B.offset x = d := by
    funext i j
    exact frame_coords (B.det_v i) _
  refine ⟨x,?_⟩
  change Indexed Ω (B.points (B.offset x))
  rwa [e]

variable [Fintype I] [∀ i, Fintype (D i)]

theorem valid_closed (hm : NullMeasurableSet Ω volume) :
    IsClosed (B.valid D Ω) := by
  rw [isClosed_iff_frequently]
  intro x hx
  let S := B.valid D Ω
  let l := 𝓝[S] x
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_frequently.mpr hx)
  have hs : ∀ᶠ y in l, Indexed Ω (B.points (B.offset y)) := self_mem_nhdsWithin
  obtain ⟨y,hy⟩ := hs.exists
  apply B.reassemble (B.offset y) hy (B.offset x)
  apply local_to_global
  intro n
  let E := fun q : Label D => B.layer Ω q.1
  let a := fun y : Vector D => fun q : Label D => B.offset y q.1 q.2
  have ht (q : Label D) : Tendsto (fun y => a y q) l (𝓝 (a x q)) :=
    (B.offset_continuous q.1 q.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let P := fun s : Set (Label D) => ∃! i, i ∈ s
  apply finite_law plane_translate (Ω := E) (fun q => B.layer_meas hm q.1)
    isOpen_ball.nullMeasurableSet isBounded_ball.measure_lt_top.ne ht P
  filter_upwards [hs] with z hz
  filter_upwards [B.select_of_indexed _ hz] with w hw _
  exact hw

omit [Fintype I] [∀ i, Fintype (D i)] in
theorem offset_change (x : Vector D) (n : ℕ) (z : Label D × Bool → ℤ)
    (i : I) (j : D i) :
    B.offset (fun a => (n:ℝ)*x a+(z a:ℝ)) i j =
      n • B.offset x i j + B.node i (z (⟨i,j⟩,false),z (⟨i,j⟩,true)) := by
  simp only [offset,node,add_smul,mul_smul,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul,smul_add]
  ac_rfl

theorem valid_progression (ha : Admissible Ω) :
    Rationalize.Progression (B.valid D Ω) (size D).factorial := by
  intro x hx k z
  let n := 1+k*(size D).factorial
  have hx' : Indexed Ω (B.points (B.offset x)) := hx
  have hm := progression_ae (balance ha hx') k
  have hsel : B.Select (fun i j => n • B.offset x i j) Ω := (B.select_count _ Ω).mpr hm
  have e : (fun a => (1+(k:ℝ)*(size D).factorial)*x a+(z a:ℝ)) =
      fun a => (n:ℝ)*x a+(z a:ℝ) := by
    simp only [n,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  rw [e]
  apply B.reassemble _ hx'
  filter_upwards [hsel] with w hw
  simp only [offset_change,sub_add_eq_sub_sub,layer_mem]
  exact hw

theorem grid_offsets (ha : Admissible Ω) (d : ∀ i, D i → Plane) (h : Indexed Ω (B.points d)) :
    ∃ (x : Vector D) (m : ℕ), Indexed Ω (B.points (B.offset x)) ∧ 0 < m ∧
      ∀ a, ∃ z : ℤ, (m:ℝ)*x a = z := by
  obtain ⟨x,hx,m,hm,hz⟩ := Rationalize.grid_point (Nat.factorial_pos _)
    (B.valid_progression ha) (B.valid_closed ha.2.1) (B.valid_nonempty d h)
  exact ⟨x,m,hx,hm,hz⟩

end PlanarTiling.Rates
