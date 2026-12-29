import PlanarTiling.SeparatingTests

/-! Flatness of a signal is tested on fixed compactly supported tests
with an arbitrary common shift tending to zero. -/
noncomputable section
namespace PlanarTiling.Distribution
open Function Asymptotics Filter Topology Flat
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Region} {v w : ℕ → Plane} {f : Scalar} {δ θ p q : SeqR}
    {I : Type} {S : Finset I} {x : I → ℕ → Plane} {C : I → ℕ → V} {u : ℕ → V}
variable {A : Type} [CommRing A] [Algebra ℂ A] {X Y : A}
variable {M : Model U V}

def Signal (M : Model U V) (S : Finset I) (x : I → ℕ → Plane) (C : I → ℕ → V)
    (f : Scalar) (w : ℕ → Plane) : SeqC :=
  fun n => ∑ i ∈ S, M.observe (w n + x i n) f (C i n)

def SignalBound (M : Model U V) (S : Finset I) (x : I → ℕ → Plane) (C : I → ℕ → V)
    (p : SeqR) : Prop :=
  ∀ f ∈ tests U, ∀ w : ℕ → Plane, Tendsto w L (𝓝 0) → Signal M S x C f w =O[L] p

def Vanishes (M : Model U V) (S : Finset I) (x : I → ℕ → Plane) (C : I → ℕ → V)
    (δ : SeqR) : Prop := ∀ k : ℕ, SignalBound M S x C (δ^k)

theorem SignalBound.weaken (h : SignalBound M S x C p) (he : p =O[L] q) :
    SignalBound M S x C q := fun f hf w hw => (h f hf w hw).trans he

theorem SignalBound.subtract (h : SignalBound M S x C p) (hv : Tendsto v L (𝓝 0)) :
    SignalBound M S (fun i => x i - v) C p := by
  intro f hf w hw
  have hh := h f hf (w-v) (by simpa only [sub_zero] using hw.sub hv)
  have he (n : ℕ) (i : I) : (w-v) n + x i n = w n + (x i-v) n := by
    simp only [Pi.sub_apply]; abel
  unfold Signal at hh ⊢
  simpa only [he] using hh

theorem SignalBound.divide (h : SignalBound M S x C (p*q)) {a : SeqC} (ha : q =O[L] a) :
    SignalBound M S x (fun i n => (a n)⁻¹ • C i n) p := by
  intro f hf w hw
  unfold Signal
  simpa only [Signal,map_smul,smul_eq_mul,Finset.mul_sum] using inv_error (h f hf w hw) ha

theorem SignalBound.jet (ho : IsOpen U) (hd : Scale θ) (hx : ∀ i ∈ S, x i =O[L] θ)
    (hc : ∀ i ∈ S, Ctrl 1 (C i)) {J : ℕ} (h : SignalBound M S x C (θ^(J+1))) :
    Ctrl (θ^(J+1)) (fun n => ∑ i ∈ S, M.jet J (x i n) (C i n)) := by
  let u := fun n => ∑ i ∈ S, M.jet J (x i n) (C i n)
  have hu : Ctrl 1 u := sumCtrl (u := fun i n => M.jet J (x i n) (C i n)) _
    fun i hi => M.jet_bound ((hx i hi).trans_tendsto hd.1) (hc i hi) _
  have ht : Ctrl (θ^(J+1)) (fun n => M.val (u n)) := by
    apply ctrl_dual (hu.map M.val)
    intro φ
    have hh := h φ.val φ.property 0 tendsto_const_nhds
    have he := IsBigO.sum (s := S) (g := θ^(J+1))
      (A := fun i n => M.observe (0+x i n) φ.val (C i n) -
        M.observe 0 φ.val (M.jet J (x i n) (C i n)))
      (fun i hi => (M.observe_taylor ho φ.property ((hx i hi).trans_tendsto hd.1)
        (w := 0) tendsto_const_nhds (hc i hi) J).trans ((hx i hi).norm_left.pow (J+1)))
    simpa only [Signal,Pi.zero_apply,Finset.sum_sub_distrib,sub_sub_cancel,
      M.observe_zero φ.property,u,map_sum,LinearMap.sum_apply] using hh.sub he
  obtain ⟨l,hl⟩ := M.val.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr M.inj)
  have e (a : V) : l (M.val a) = a := LinearMap.congr_fun hl a
  simpa only [e] using ht.map l

end PlanarTiling.Distribution
