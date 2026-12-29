import PlanarTiling.FlatSignals

/-! At comparable scales project the jets to a domain, apply algebraic
separation, and pull the estimates back to the distribution coefficients. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Asymptotics Filter Topology Flat
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Region} {v w : ℕ → Plane} {f : Scalar} {δ θ p q : SeqR}
    {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → V} {u : ℕ → V}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y : A}
variable {M : Model U V}

theorem Probes.comparable_case [IsDomain A] (ht : Probes M X Y)
    (ho : IsOpen U) (hd : Scale θ) (hx : ∀ i ∈ S, x i =O[L] θ)
    (ha : Apart θ S x) (hc : ∀ i ∈ S, Ctrl 1 (C i)) (hz : Vanishes M S x C θ) :
    ∀ i ∈ S, FlatAt θ (C i) := by
  intro i hi
  apply flat_by_separation (hc i hi)
  intro a hne
  obtain ⟨g,hg,hga⟩ := ht.separates a hne
  obtain ⟨f,hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ (g a)).mp hga)
  refine ⟨f.comp g,hf,?_⟩
  have he : Cancels θ X Y S x (fun i n => g (C i n)) := by
    intro J
    have hh := (SignalBound.jet ho hd hx hc (hz (J+1))).map g
    simpa only [map_sum,hg.jet] using hh
  exact (comparable hd ht.detects hx ha (fun i hi => (hc i hi).map g) he i hi).scalar f

theorem choose_scale (hp : Positions S x) (hs : Spacing δ S x) (hc : OneCluster δ S x)
    {i : I} (hi : i ∈ S) :
    ∃ θ : SeqR, Scale θ ∧ δ =O[L] θ ∧ (∃ k : ℕ, 0 < k ∧ (θ^k) =O[L] δ) ∧
      ∀ j ∈ S, (x j - x i) =O[L] θ := by
  obtain ⟨θ,hθ,he,hw⟩ := hp.cover hs hc hi
  rcases total_order δ θ with h|h
  · exact ⟨θ,hθ,h,he,hw⟩
  exact ⟨δ,hs.scale,isBigO_refl _ _,⟨1,one_pos,by rw [pow_one]; exact isBigO_refl _ _⟩,
    fun j hj => (hw j hj).trans h⟩

theorem Probes.single_cluster [IsDomain A] (ht : Probes M X Y)
    (ho : IsOpen U) (hp : Positions S x) (hs : Spacing δ S x) (hg : OneCluster δ S x)
    (hc : ∀ i ∈ S, Ctrl 1 (C i)) (hz : Vanishes M S x C δ) :
    ∀ i ∈ S, FlatAt δ (C i) := by
  intro i hi
  obtain ⟨θ,hd,he,⟨k,hk,hw⟩,hx⟩ := choose_scale hp hs hg hi
  have hv : Vanishes M S (fun j => x j - x i) C θ := fun l =>
    ((hz l).subtract (hp.small _ hi)).weaken (he.pow l)
  have hh := ht.comparable_case ho hd hx (hs.apart hk hw i) hc hv i hi
  exact fun m => ((hh.pow k) m).trans (hw.pow m)

def Separates (M : Model U V) (S : Finset I) (x : I → ℕ → Plane) :=
  ∀ (δ : SeqR), Spacing δ S x → ∀ (C : I → ℕ → V), (∀ i ∈ S, Ctrl 1 (C i)) →
    Vanishes M S x C δ → ∀ i ∈ S, FlatAt δ (C i)

theorem Separates.with_error (hs : Separates M S x) (hn : S.Nonempty) (he : Spacing θ S x)
    (hc : ∀ i ∈ S, Ctrl 1 (C i)) (hz : ∀ k : ℕ, SignalBound M S x C (θ^k*q)) :
    ∀ i ∈ S, Ctrl q (C i) := by
  apply uniform_control hn hc he.scale
  intro a ha hb
  exact hs θ he _ hb fun k => (hz k).divide ha

end PlanarTiling.Distribution
