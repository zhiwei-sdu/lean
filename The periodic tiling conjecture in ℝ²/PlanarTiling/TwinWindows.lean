import PlanarTiling.MinimalWindows

/-! Finite local complexity yields an equal pair of generating lists
in a sufficiently long interval of minimum rank. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}
open Module
variable {L M : ℝ}

def relative (w : Signal) (b L : ℝ) := (fun x => x-b) '' patch w b L

theorem relative_subset (hb : b ∈ support w) (L : ℝ) :
    relative w b L ⊆ (support w - support w) ∩ Icc 0 L := by
  rintro _ ⟨x,⟨hx,hl,hr⟩,rfl⟩
  exact ⟨sub_mem_sub hx hb,by linarith,by linarith⟩

theorem relative_maps (h : relative w a L = relative w b L) :
    MapsTo (move (b-a)) (block w a L) (block w b L) := by
  apply Submodule.mapsTo_span
  rintro _ ⟨x,hx,rfl⟩
  have he : x-a ∈ relative w b L := h ▸ (show x-a ∈ relative w a L from ⟨x,hx,rfl⟩)
  obtain ⟨y,hy,he⟩ := he
  exact ⟨y,hy,by rw [move_comp,show b-a+x=y by linarith]⟩

theorem twin_start (hg : Kernel g R) (hd : FLC (support w)) (h : Constant g w c)
    (hn : w ≠ 0) (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, ∃ b ∈ support w, ∃ b' ∈ support w,
      a ≤ b ∧ b < b' ∧ b' ≤ a+M ∧ relative w b L = relative w b' L := by
  classical
  let P := 𝒫 ((support w - support w) ∩ Icc 0 L)
  have hf : P.Finite := (hd _ isCompact_Icc.isBounded).powerset
  letI := hf.fintype
  let N := Fintype.card ↥P
  have hr := hg.1
  refine ⟨(N:ℝ)*(5*R)+4*R,by positivity,?_⟩
  intro a
  choose f h₁ h₂ using fun i : Fin (N+1) =>
    no_hole hg hd.localfinite h hn (a + (i.val:ℝ)*(5*R)+2*R)
  have h₃ (i : Fin (N+1)) : a ≤ f i ∧ f i ≤ a + ((N:ℝ)*(5*R)+4*R) := by
    have hl := abs_le.mp (h₂ i)
    have hi : (i.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    constructor
    · linarith [show 0 ≤ (i.val:ℝ) * (5*R) by positivity]
    linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ 5*R by positivity)]
  have hm : StrictMono f := by
    intro i j hij
    have hij' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    linarith [(abs_le.mp (h₂ i)).2,(abs_le.mp (h₂ j)).1,
      mul_le_mul_of_nonneg_right hij' (show 0 ≤ 5*R by positivity)]
  let F : Fin (N+1) → ↥P := fun i => ⟨_,relative_subset (h₁ i) L⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self N)
  rcases lt_or_gt_of_ne hij with hij|hij
  · exact ⟨_,h₁ i,_,h₁ j,(h₃ i).1,hm hij,(h₃ j).2,congrArg Subtype.val he⟩
  exact ⟨_,h₁ j,_,h₁ i,(h₃ j).1,hm hij,(h₃ i).2,congrArg Subtype.val he.symm⟩

end PlanarTiling.Frequency
