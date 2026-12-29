import PlanarTiling.TwinWindows
import PlanarTiling.Cell

/-! A periodic subspace forces the original support into a finite union
of cosets. We need no recurrence hypothesis on the amplitudes. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}
open Module
variable {L M : ℝ}

def OnGrid (S D : Set ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ S, ∃ b ∈ D, ∃ n : ℤ, x = b + n*t

theorem iterate_move {V : Submodule ℂ Signal} (hw : w ∈ V)
    (hp : MapsTo (move t) V V) (hm : MapsTo (move (-t)) V V) (k : ℤ) :
    move ((k:ℝ)*t) w ∈ V := by
  induction k using Int.induction_on with
  | zero => simpa only [Int.cast_zero,zero_mul,move_zero] using hw
  | succ n ih =>
    have he := hp ih
    rw [move_comp] at he
    simpa only [Int.cast_add,Int.cast_one,add_mul,one_mul,add_comm t] using he
  | pred n ih =>
    have he := hm ih
    rw [move_comp] at he
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_eq_neg_add]
    exact he

theorem periodic_window (hg : Kernel g R) (hd : FLC (support w)) (hb : Controlled w)
    (h : Constant g w c) (hn : w ≠ 0) :
    ∃ a t : ℝ, 0 < t ∧ ∀ k : ℤ, support (move ((k:ℝ)*t) (move a w)) ⊆ support w - support w := by
  letI := finite_solutions hg hd
  have hne : (support w).Nonempty := by
    by_contra H
    exact hn (funext fun x => by_contra fun h' => H ⟨x,h'⟩)
  obtain ⟨L,hL,hmin⟩ := wide_span hne (block_in hg hd hb h)
  obtain ⟨M,hM,hwide⟩ := twin_start hg hd h hn L
  obtain ⟨a,ha,he⟩ := hmin (M+L) (add_nonneg hM hL)
  obtain ⟨b,hb',d,hd',h₁,h₂,h₃,h₄⟩ := hwide a
  have eb := he b hb' h₁ (by linarith)
  have ed := he d hd' (by linarith) (by linarith)
  have hp := relative_maps h₄
  have hm := relative_maps h₄.symm
  rw [eb,ed] at hp
  rw [eb,ed,← neg_sub] at hm
  have hw : move a w ∈ block w a (M+L) :=
    Submodule.subset_span ⟨a,⟨ha,le_rfl,by linarith⟩,rfl⟩
  refine ⟨a,d-b,sub_pos.mpr h₂,fun k => ?_⟩
  exact ((mem_solutions hg hd).mp
    (block_in hg hd hb h a (M+L) (iterate_move hw hp hm k))).1

theorem finite_grid (hg : Kernel g R) (hd : FLC (support w)) (hb : Controlled w)
    (h : Constant g w c) (hn : w ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ D : Set ℝ, D.Finite ∧ OnGrid (support w) D t := by
  obtain ⟨a,t,ht,hs⟩ := periodic_window hg hd hb h hn
  let E := (support w - support w) ∩ Ico 0 t
  have he : E.Finite := hd _ (isCompact_Icc.isBounded.subset Ico_subset_Icc_self)
  refine ⟨t,ht,_,he.image (fun z => a+z),?_⟩
  intro x hx
  let k := ⌊(x-a)/t⌋
  let z := Cycle.wrap t (x-a)
  have h₁ : x = a+z+(k:ℝ)*t := by unfold z k Cycle.wrap; ring
  have h₂ : z ∈ support (move ((k:ℝ)*t) (move a w)) := by
    rw [mem_support,move_apply,move_apply,show z+k*t+a=x by linarith]
    exact hx
  have h₃ : z ∈ E := ⟨hs k h₂,Cycle.wrap_in ht _⟩
  exact ⟨_,mem_image_of_mem _ h₃,k,h₁⟩

end PlanarTiling.Frequency
