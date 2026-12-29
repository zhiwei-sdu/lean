import PlanarTiling.Convolution

/-! Taking one extra difference handles a periodic target, including
the constant target of a tiling. The product keeps repeated steps. -/
noncomputable section
namespace PlanarTiling.Shift
open Set MeasureTheory Function Filter

theorem delta_bound {f : Config} {B : ℕ} (h : ∀ x, (f x).natAbs ≤ B) (v x : Plane) :
    (act (delta v) f x).natAbs ≤ B+B := by
  rw [delta_apply]
  have := h x
  have := h (x+v)
  omega

theorem push_delta {f : Config} {p : Plane} (hp : p ≠ 0)
    (h : ProductZero (act (delta p) f)) : ProductZero f := by
  classical
  obtain ⟨s,v,hv,he⟩ := h
  obtain ⟨a,_,ha⟩ := (infinite_univ : (univ : Region).Infinite).exists_notMem_finset s
  let w := fun x => if x = a then p else v x
  have eq : differences (insert a s) w = differences s v * delta p := by
    rw [differences,Finset.prod_insert ha,show w a = p from if_pos rfl,mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi =>
      congrArg delta (show w i = v i from if_neg (show i ≠ a from fun h => ha (h ▸ hi)))
  refine ⟨insert a s,w,?_,?_⟩
  · intro i hi
    unfold w
    split
    · exact hp
    · rename_i hne
      exact hv i ((Finset.mem_insert.mp hi).resolve_left hne)
  · rw [eq,← act_product]
    exact he

theorem differences_of_periodic {Ω : Region} (ha : Admissible Ω)
    {M : Config} (hl : FLC (support M)) {B : ℕ} (hb : ∀ x, (M x).natAbs ≤ B)
    {p : Plane} (hp : p ≠ 0)
    (he : ∀ᵐ x ∂volume, conv (lamp Ω) M x = conv (lamp Ω) M (x+p)) :
    ProductZero M := by
  apply push_delta hp
  refine signed_differences ha (delta_finite hl p) (delta_bound hb p) ?_
  filter_upwards [he] with x hx
  rw [conv_delta (by rw [lamp_support]; exact ha.1) hl,hx,sub_self]

theorem product_of_tiling {Ω Λ : Region} (ha : Admissible Ω) (hc : Covers Ω Λ) (hl : FLC Λ) :
    ProductZero (lamp Λ) := by
  let p : Plane := (1,0)
  have hp : p ≠ 0 := by simp [p]
  refine differences_of_periodic ha (by rwa [lamp_support]) (lamp_bound Λ) hp ?_
  filter_upwards [conv_one hc,(plane_translate (-p)).quasiMeasurePreserving.ae (conv_one hc)]
    with x hx hy
  rw [hx]
  simpa only [sub_neg_eq_add] using hy.symm

theorem product_of_target {Ω Λ U : Region} (ha : Admissible Ω) (hl : FLC Λ)
    (hc : ∀ᵐ x ∂volume, conv (lamp Ω) (lamp Λ) x = lamp U x) (hu : HasPeriod U) :
    ProductZero (lamp Λ) := by
  obtain ⟨p,hp,hU⟩ := hu
  refine differences_of_periodic ha (by rwa [lamp_support]) (lamp_bound Λ) hp ?_
  filter_upwards [hc,(plane_translate (-p)).quasiMeasurePreserving.ae hc] with x hx hy
  rw [sub_neg_eq_add] at hy
  rw [hx,hy]
  by_cases h : x ∈ U
  · rw [lamp_on h,lamp_on ((hU x).mp h)]
  · rw [lamp_off h,lamp_off (mt (hU x).mpr h)]

theorem periodic_of_single {Λ : Region} {p : Plane} (h : act (delta p) (lamp Λ) = 0) :
    Period Λ p := by
  intro x
  have he := congrFun h x
  rw [delta_apply,Pi.zero_apply,sub_eq_zero] at he
  constructor
  · intro hx
    by_contra hn
    rw [lamp_on hx,lamp_off hn] at he
    contradiction
  · intro hx
    by_contra hn
    rw [lamp_on hx,lamp_off hn] at he
    contradiction

end PlanarTiling.Shift
