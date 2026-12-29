import PlanarTiling.ClusterTaylor

/-! Multi-scale separation. The outer induction controls coefficients
on representatives at a prescribed fine order. The inner application
recovers all original coefficients in each fiber. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Asymptotics Filter Topology Flat
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Region} {v w : ℕ → Plane} {f : Scalar} {δ θ p q : SeqR}
    {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → V} {u : ℕ → V}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y : A}
variable {M : Model U V}

theorem fiber_vanishes [DecidableEq I] {g : I → I} (ho : IsOpen U)
    (hp : Positions S x) (hs : Spacing δ S x) (hg : Clustering δ S x g)
    (hn : ¬OneCluster δ S x) (hc : ∀ i ∈ S, Ctrl 1 (C i))
    (hz : Vanishes M S x C δ) (hr : Separates M (S.image g) x)
    {j : I} (hj : j ∈ S.image g) : Vanishes M (fiber S g j) x C δ := by
  obtain ⟨θ,hθ,he⟩ := hg.transverse hs hn hp
  intro k
  choose! T ht using fun i hi => approximate_one M ho
    (hp.small i hi) (hp.small _ (hg.mem i hi)) (hg.close _ hi) (hc _ hi) k
  have hb := collapse_bound ht (hz (k+1))
  have hq (l : ℕ) : SignalBound M (S.image g) x (collapse S g T) (θ^l * δ^k) := by
    apply hb.weaken
    rw [pow_succ']
    exact (he l).mul (isBigO_refl _ _)
  have hu := hr.with_error ⟨j,hj⟩ hθ (fun i _ =>
    collapse_ctrl (fun a ha => (ht a ha).1) g i) hq j hj
  intro f hf w hw
  have ht' := (collapse_error ht hf hw j).trans (hs.scale.weaken (Nat.le_succ _))
  have hw' : Tendsto (fun n => w n + x j n) L (𝓝 0) := by
    simpa only [add_zero] using hw.add (hp.small j (Finset.image_subset_iff.mpr hg.mem hj))
  simpa only [sub_add_cancel] using ht'.add (M.observe_bound ho hf hw' hu)

theorem Probes.separation [IsDomain A] (ht : Probes M X Y) (ho : IsOpen U)
    (hp : Positions S x) : Separates M S x := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    intro δ hs C hc hz
    by_cases hn : OneCluster δ S x
    · exact ht.single_cluster ho hp hs hn hc hz
    intro i hi
    obtain ⟨g,hg⟩ := clustering δ x (show S.Nonempty from ⟨i,hi⟩)
    have hm := Finset.image_subset_iff.mpr hg.mem
    have hr := ih (S.image g) ⟨hm,fun h =>
      (not_le_of_gt (hg.fewer hs hn)) (Finset.card_le_card h)⟩ (hp.restrict hm)
    have h := fiber_vanishes ho hp hs hg hn hc hz hr (Finset.mem_image_of_mem g hi)
    have hf := fiber_subset S g (g i)
    have hi' := ih (fiber S g (g i)) ⟨hf,fun h' =>
      (not_le_of_gt (hg.smaller hn _)) (Finset.card_le_card h')⟩ (hp.restrict hf)
    exact hi' _ (hs.cluster hf (hg.same _)) C (fun j hj => hc j (hf hj)) h i
      (Finset.mem_filter.mpr ⟨hi,rfl⟩)

end PlanarTiling.Distribution
