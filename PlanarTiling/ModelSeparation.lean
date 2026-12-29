import PlanarTiling.ArbitraryScales

/-! For constant coefficients a local identity gives zero on every
moving test. Separation at a single ultrafilter then gives exact equality. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Asymptotics Filter Topology Flat
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Region} {v w : ℕ → Plane} {f : Scalar} {δ θ p q : SeqR}
    {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → V} {u : ℕ → V}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y : A}
variable {M : Model U V}

theorem exists_spacing (h : Positions S x) : ∃ δ, Spacing δ S x := by
  by_cases hm : Many S
  · obtain ⟨_,_,_,_,_,hs⟩ := h.closest hm
    exact ⟨_,hs⟩
  refine ⟨fun n => 1 / ((n:ℝ)+1),⟨tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    tailU_le,Eventually.of_forall fun _ => by positivity⟩,?_,fun he => (hm he).elim⟩
  exact fun i hi j hj he => (hm ⟨i,hi,j,hj,he⟩).elim

theorem flat_constant (hd : Scale δ) {a : V} (ha : FlatAt δ (fun _ => a)) : a = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ a).mp
  intro f
  have h := (ha 1).scalar f
  rw [pow_one] at h
  exact tendsto_nhds_unique tendsto_const_nhds (h.trans_tendsto hd.1)

variable [Fintype I] {F : I → V} {h : ℕ → I → Plane}

theorem local_vanishes (ho : IsOpen U) (he : LocalZero (fun i => M.val (F i)) h) (δ : SeqR) :
    Vanishes M Finset.univ (fun i n => h n i) (fun i _ => F i) δ := by
  intro k f hf w hw
  obtain ⟨K,hk,hu,hf⟩ := hf
  obtain ⟨r,hr,hs⟩ := hk.exists_cthickening_subset_open ho hu
  apply (isBigO_zero _ _).congr' _ EventuallyEq.rfl
  apply EventuallyEq.symm
  filter_upwards [(he _ hk.cthickening hs).filter_mono tailU_le,
    hw.eventually (Metric.ball_mem_nhds _ hr)] with n hn hm
  rw [dist_zero_right] at hm
  have e := hn _ (hf.translated hm.le)
  simp only [trans_add,add_comm _ (w n)] at e
  exact e

theorem Probes.zero [IsDomain A] (ht : Probes M X Y) (ho : IsOpen U)
    (hs : Shrink h) (hi : ∀ n, Injective (h n)) (he : LocalZero (fun i => M.val (F i)) h) :
    ∀ i, F i = 0 := by
  have hp : Positions Finset.univ (fun i n => h n i) :=
    ⟨fun i _ => (hs i).mono_left tailU_le,
     fun _ _ _ _ hne => Eventually.of_forall fun n => (hi n).ne hne⟩
  obtain ⟨δ,hδ⟩ := exists_spacing hp
  intro i
  exact flat_constant hδ.scale (ht.separation ho hp δ hδ _ (fun j _ => fixed (F j))
    (local_vanishes ho he δ) i (Finset.mem_univ i))

end PlanarTiling.Distribution
