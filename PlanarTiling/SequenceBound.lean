import PlanarTiling.FlatQuotient

/-! On an algebraic vector space a controlled sequence is a finite
linear combination of fixed vectors with scalar coefficients of the
specified order. No norm on the ambient vector space is needed. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {x y : ℕ → V} {p q : SeqR}

def bounds (V : Type) [AddCommGroup V] [Module ℂ V] (p : SeqR) : Submodule ℂ (ℕ → V) :=
  Submodule.span ℂ {x | ∃ (a : SeqC) (v : V), a =O[L] p ∧ x = fun n => a n • v}

def Ctrl (p : SeqR) (x : ℕ → V) := x ∈ bounds V p

theorem single (v : V) (ha : a =O[L] p) : Ctrl p (fun n => a n • v) :=
  Submodule.subset_span ⟨a,v,ha,rfl⟩

theorem null (p : SeqR) (V : Type) [AddCommGroup V] [Module ℂ V] :
    Ctrl p (fun _ => (0 : V)) := (bounds V p).zero_mem

theorem fixed (v : V) : Ctrl 1 (fun _ => v) := by
  simpa only [one_smul] using single v (isBigO_const_const (1:ℂ) (one_ne_zero : (1:ℝ) ≠ 0) L)

theorem Ctrl.add (hx : Ctrl p x) (hy : Ctrl p y) : Ctrl p (fun i => x i + y i) :=
  (bounds V p).add_mem hx hy

theorem Ctrl.sub (hx : Ctrl p x) (hy : Ctrl p y) : Ctrl p (fun i => x i - y i) :=
  (bounds V p).sub_mem hx hy

theorem Ctrl.scale (hx : Ctrl p x) (r : ℂ) : Ctrl p (fun i => r • x i) :=
  (bounds V p).smul_mem r hx

theorem sumCtrl {ι : Type} (s : Finset ι) {u : ι → ℕ → V}
    (h : ∀ i ∈ s, Ctrl p (u i)) : Ctrl p (fun n => ∑ i ∈ s, u i n) := by
  have e : Ctrl p (∑ i ∈ s, u i) := (bounds V p).sum_mem h
  exact (show (∑ i ∈ s, u i) = fun n => ∑ i ∈ s, u i n from
    funext fun n => Finset.sum_apply n s u) ▸ e

theorem inductionCtrl {P : (ℕ → V) → Prop} (hx : Ctrl p x)
    (gen : ∀ (a : SeqC) (v : V), a =O[L] p → P (fun n => a n • v))
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ (z : ℂ) u, P u → P (z • u)) : P x := by
  unfold Ctrl bounds at hx
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨a,v,ha,rfl⟩ := h; exact gen a v ha
  | zero => exact zero
  | add u v _ _ hu hv => exact add u v hu hv
  | smul z u _ hu => exact smul z u hu

theorem Ctrl.trans (hx : Ctrl p x) (h : p =O[L] q) : Ctrl q x :=
  inductionCtrl (P := Ctrl q) hx (fun _ v ha => single v (ha.trans h))
    (null _ _) (fun _ _ => Ctrl.add) (fun z _ e => e.scale z)

theorem Ctrl.map (hx : Ctrl p x) (f : V →ₗ[ℂ] W) : Ctrl p (fun n => f (x n)) := by
  apply inductionCtrl (P := fun y => Ctrl p (fun n => f (y n))) hx
  · intro a v ha
    simp only [map_smul]
    exact single _ ha
  · simp only [Pi.zero_apply,map_zero]
    exact null _ _
  · intro u v h k
    simp only [Pi.add_apply,map_add]
    exact h.add k
  intro z u h
  simp only [Pi.smul_apply,map_smul]
  exact h.scale _

theorem Ctrl.scalar (hx : Ctrl p x) (f : V →ₗ[ℂ] ℂ) : (fun n => f (x n)) =O[L] p := by
  apply inductionCtrl (P := fun y => (fun n => f (y n)) =O[L] p) hx
  · intro a v ha
    simp only [map_smul,smul_eq_mul,mul_comm _ (f v)]
    exact ha.const_mul_left _
  · simp only [Pi.zero_apply,map_zero]
    exact isBigO_zero _ _
  · intro u v h k
    simp only [Pi.add_apply,map_add]
    exact h.add k
  intro z u h
  simp only [Pi.smul_apply,map_smul,smul_eq_mul]
  exact h.const_mul_left _

end PlanarTiling.Flat
