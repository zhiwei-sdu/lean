import PlanarTiling.SingleCluster

/-! For a prescribed order at the fine scale, truncate each translation
about its representative. The truncation degrees are chosen before
quantifying over tests and moving common translations. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Asymptotics Filter Topology Flat
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Region} {v w : ℕ → Plane} {f : Scalar} {δ θ p q : SeqR}
    {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → V} {u : ℕ → V}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y : A}
variable {M : Model U V}
variable {g : I → I}

def Approximates (M : Model U V) (v w : ℕ → Plane) (u t : ℕ → V) (p : SeqR) : Prop :=
  Ctrl 1 t ∧ ∀ f ∈ tests U, ∀ z : ℕ → Plane, Tendsto z L (𝓝 0) →
    (fun n => M.observe (z n + v n) f (u n) - M.observe (z n + w n) f (t n)) =O[L] p

theorem approximate_one (M : Model U V) (ho : IsOpen U)
    (hv : Tendsto v L (𝓝 0)) (hw : Tendsto w L (𝓝 0)) (h : Close δ (v-w))
    (hu : Ctrl 1 u) (k : ℕ) :
    ∃ t, Approximates M v w u t (δ^(k+1)) := by
  obtain ⟨m,hm,he⟩ := h
  obtain ⟨J,hJ⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm (Nat.succ_pos k)).ne'
  have hq : (mag (v-w) ^ (J+1)) =O[L] (δ^(k+1)) := by
    change m * (k+1) = J+1 at hJ
    rw [← hJ,pow_mul]
    exact he.pow (k+1)
  have hd : Tendsto (v-w) L (𝓝 0) := by simpa only [sub_zero] using hv.sub hw
  refine ⟨fun n => M.jet J ((v-w) n) (u n),M.jet_bound hd hu J,?_⟩
  intro f hf z hz
  have ha : Tendsto (z+w) L (𝓝 0) := by simpa only [add_zero] using hz.add hw
  have e (n : ℕ) : (z+w) n + (v-w) n = z n + v n := by
    simp only [Pi.add_apply,Pi.sub_apply]; abel
  simpa only [e] using (M.observe_taylor ho hf hd ha hu J).trans hq

variable [DecidableEq I]

def collapse (S : Finset I) (g : I → I) (T : I → ℕ → V) (j : I) (n : ℕ) :=
  ∑ i ∈ fiber S g j, T i n

theorem collapse_ctrl {T : I → ℕ → V} (hc : ∀ i ∈ S, Ctrl 1 (T i)) (g : I → I) (j : I) :
    Ctrl 1 (collapse S g T j) :=
  sumCtrl (fiber S g j) fun i hi => hc i (fiber_subset _ _ _ hi)

theorem collapse_error {T : I → ℕ → V} (ht : ∀ i ∈ S,
    Approximates M (x i) (x (g i)) (C i) (T i) p) (hf : f ∈ tests U)
    (hw : Tendsto w L (𝓝 0)) (j : I) :
    (fun n => Signal M (fiber S g j) x C f w n -
      M.observe (w n + x j n) f (collapse S g T j n)) =O[L] p := by
  simp only [Signal,collapse,map_sum,← Finset.sum_sub_distrib]
  apply IsBigO.sum (A := fun i n =>
    M.observe (w n + x i n) f (C i n) - M.observe (w n + x j n) f (T i n))
  intro i hi
  obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
  exact h ▸ (ht i hi).2 _ hf _ hw

theorem collapse_bound {T : I → ℕ → V} (ht : ∀ i ∈ S,
    Approximates M (x i) (x (g i)) (C i) (T i) p) (h : SignalBound M S x C p) :
    SignalBound M (S.image g) x (collapse S g T) p := by
  intro f hf w hw
  have he := IsBigO.sum (s := S.image g)
    (A := fun j n => Signal M (fiber S g j) x C f w n -
      M.observe (w n + x j n) f (collapse S g T j n))
    (fun j _ => collapse_error ht hf hw j)
  have hh (n : ℕ) : ∑ j ∈ S.image g, Signal M (fiber S g j) x C f w n = Signal M S x C f w n :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi)
      (fun i => M.observe (w n + x i n) f (C i n))
  simp only [Finset.sum_sub_distrib,hh] at he
  simpa only [sub_sub_cancel] using (h _ hf _ hw).sub he

end PlanarTiling.Distribution
