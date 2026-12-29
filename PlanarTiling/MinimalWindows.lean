import PlanarTiling.WindowDimension

/-! A window whose translates span as little as possible. Maximizing the
minimum dimension makes all the relevant shorter subwindows span the same space. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Metric Filter Topology MeasureTheory
open scoped Pointwise
variable {g f w v : ℝ → ℂ} {S D : Set ℝ} {a b R t σ δ x y : ℝ} {c u : ℂ}
open Module
variable {L M : ℝ}

def move (a : ℝ) : Signal →ₗ[ℂ] Signal where
  toFun w x := w (x+a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem move_apply (a : ℝ) (w : Signal) (x : ℝ) : move a w x = w (x+a) := rfl

theorem move_comp (a b : ℝ) (w : Signal) : move a (move b w) = move (a+b) w := by
  funext x
  simp only [move_apply,add_assoc]

theorem move_zero (w : Signal) : move 0 w = w := by funext x; simp [move_apply]

def patch (w : Signal) (b L : ℝ) := support w ∩ Icc b (b+L)

def block (w : Signal) (b L : ℝ) := Submodule.span ℂ ((fun a => move a w) '' patch w b L)

theorem block_in (hg : Kernel g R) (hd : FLC (support w)) (hb : Controlled w)
    (h : Constant g w c) (a L : ℝ) : block w a L ≤ solutions hg hd := by
  rw [block,Submodule.span_le]
  rintro _ ⟨b,hh,rfl⟩
  refine (mem_solutions hg hd).mpr ⟨?_,?_,c,h.shift b⟩
  · intro x hx
    exact ⟨x+b,hx,b,hh.1,add_sub_cancel_right _ _⟩
  obtain ⟨C,hC⟩ := hb
  exact ⟨C,fun x => hC (x+b)⟩

theorem block_mono (hab : a ≤ b) (h : b+L ≤ a+M) : block w b L ≤ block w a M :=
  Submodule.span_mono (image_mono (inter_subset_inter_right _ (Icc_subset_Icc hab h)))

def minima (w : Signal) (L : ℝ) : ℕ :=
  sInf (range fun b : ↥(support w) => finrank ℂ (block w b.val L))

theorem minima_le (w : Signal) (L : ℝ) (b : ℝ) (hb : b ∈ support w) :
    minima w L ≤ finrank ℂ (block w b L) := Nat.sInf_le ⟨⟨b,hb⟩,rfl⟩

theorem wide_span {V : Submodule ℂ Signal} [FiniteDimensional ℂ V]
    (hn : (support w).Nonempty) (hv : ∀ a L, block w a L ≤ V) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ M : ℝ, 0 ≤ M → ∃ a ∈ support w, ∀ b ∈ support w,
      a ≤ b → b+L ≤ a+M → block w b L = block w a M := by
  obtain ⟨x,hx⟩ := hn
  let A := minima w '' Ici 0
  have hb : BddAbove A := by
    refine ⟨finrank ℂ V,?_⟩
    rintro _ ⟨L,_,rfl⟩
    exact (minima_le w L x hx).trans (Submodule.finrank_mono (hv x L))
  obtain ⟨L,hL,he⟩ := Nat.sSup_mem (s := A) ⟨_,0,by simp,rfl⟩ hb
  refine ⟨L,hL,?_⟩
  intro M hM
  obtain ⟨a,ha⟩ := Nat.sInf_mem (s := range fun b : ↥(support w) => finrank ℂ (block w b.val M))
    ⟨_,⟨x,hx⟩,rfl⟩
  change finrank ℂ (block w a.val M) = minima w M at ha
  refine ⟨a.val,a.property,?_⟩
  intro b hbw h₁ h₂
  letI := Submodule.finiteDimensional_of_le (hv a.val M)
  apply Submodule.eq_of_le_of_finrank_le (block_mono h₁ h₂)
  rw [ha]
  refine le_trans ?_ (minima_le w L b hbw)
  rw [he]
  exact le_csSup hb ⟨M,hM,rfl⟩

end PlanarTiling.Frequency
