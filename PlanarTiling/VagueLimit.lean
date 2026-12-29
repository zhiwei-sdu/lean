import PlanarTiling.VagueTests

/-! A matched list of sites converges against every test. In
particular ultrafilter limits preserve the vague compact systems. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}

theorem count_finite {I : Type*} [Fintype I] (z : I → Plane) (hz : Injective z)
    (hm : ∀ i, z i ∈ A) (φ : Test)
    (he : ∀ p ∈ A, p ∈ tsupport φ.val → ∃ i, z i = p) :
    count A φ = ∑ i, φ.val (z i) := by
  classical
  let s := Finset.univ.image z
  have hs : support (fun p => (lamp A p : ℝ) * φ.val p) ⊆ ↑s := by
    intro p hp
    have ha : p ∈ A := by
      by_contra hn
      exact left_ne_zero_of_mul hp (by rw [lamp_off hn,Int.cast_zero])
    obtain ⟨i,hi⟩ := he p ha (subset_tsupport _ (right_ne_zero_of_mul hp))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  rw [count,read,finsum_eq_sum_of_support_subset _ hs]
  unfold s
  rw [Finset.sum_image hz.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lamp_on (hm i),Int.cast_one,one_mul]

theorem matched_count (H : Tracks l A C m) (hl : LocFinite A) :
    Tendsto (fun i => count (C i)) l (𝓝 (count A)) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro φ
  let D := tsupport φ.val
  have hd : IsCompact D := φ.property.2.isCompact
  have hf : {a : ↥A | a.val ∈ D}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    apply (hl _ hd.isBounded).subset
    rintro _ ⟨a,ha',rfl⟩
    exact ⟨a.property,ha'⟩
  let s := hf.toFinset
  have he := count_finite (A := A) (fun a : ↥s => a.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun i => i.val.property) φ
    (fun x hx ht => ⟨⟨⟨x,hx⟩,hf.mem_toFinset.mpr ht⟩,rfl⟩)
  rw [he]
  have ht : Tendsto (fun n => ∑ i : ↥s, φ.val (m n i.val)) l
      (𝓝 (∑ i : ↥s, φ.val i.val.val)) :=
    tendsto_finset_sum _ fun i _ => (φ.property.1.tendsto _).comp (H.near i.val)
  apply ht.congr'
  filter_upwards [H.exhaust D hd,H.inject s,eventually_all.mpr
    (fun a : ↥s => H.mem a.val)] with n h₁ h₂ h₃
  symm
  apply count_finite _ h₂ h₃
  intro p hp hp'
  obtain ⟨a,ha,he'⟩ := h₁ p hp hp'
  exact ⟨⟨a,hf.mem_toFinset.mpr ha⟩,he'⟩

theorem count_limit (ha : Admissible Ω) (hc : ∀ᶠ n in (u : Filter X), Covers Ω (C n)) :
    Tendsto (fun n => count (C n)) (u : Filter X)
      (𝓝 (count (Sites.limit (u : Filter X) C))) := by
  obtain ⟨h,m,H⟩ := compact_tilings ha hc
  exact matched_count H (h.locFinite ha)

theorem count_closed {F : Set Region} (ha : Admissible Ω)
    (hc : ∀ A ∈ F, Covers Ω A) (hk : IsCompact (count '' F)) : Project.LimitClosed F := by
  intro Y u C h
  have h' := Eventually.of_forall (f := (u : Filter Y)) (fun n => hc _ (h n))
  have he := hk.isClosed.mem_of_tendsto (count_limit ha h')
    (Eventually.of_forall fun i => mem_image_of_mem _ (h i))
  obtain ⟨A,hA,heq⟩ := he
  exact count_injective ((hc A hA).locFinite ha) ((compact_tilings ha h').1.locFinite ha)
    heq ▸ hA

end PlanarTiling.Vague
