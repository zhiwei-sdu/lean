import PlanarTiling.StripSections

/-! Integrate over one vertical period of a periodic component. The
horizontal periodization does not depend on the shear of its lattice. -/
noncomputable section
namespace PlanarTiling.Strip
open Set Function MeasureTheory Filter
variable {Ω V : Region} {N : ℝ}

def fold (f : ℝ → ENNReal) (N x : ℝ) : ENNReal := ∑' n : ℤ, f (x - n*N)

namespace Layer
variable (L : Layer N)

def cut (V : Region) (x : ℝ) (i : ↥L.D × ℤ × ℤ) : Set ℝ :=
  window (Prod.mk (x - i.1.val.1 - i.2.1*N) ⁻¹' V)
    L.t (i.1.val.2 + i.2.1 * L.s) i.2.2

theorem cut_spec (V : Region) (x : ℝ) (i : ↥L.D × ℤ × ℤ) (y : ℝ) :
    y ∈ L.cut V x i ↔ y ∈ Ico 0 L.t ∧ (x,y) - L.node i ∈ V := by
  have hp : (x,y) - L.node i =
      (x-i.1.val.1-i.2.1*N,y-(i.1.val.2+i.2.1*L.s+i.2.2*L.t)) := by
    ext <;> simp only [node,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd] <;> simp only [zsmul_eq_mul] <;> ring
  rw [hp]
  exact Iff.rfl

theorem sum_cut (hv : MeasurableSet V) (x : ℝ) :
    ∑' i, volume (L.cut V x i) = ∑ b : ↥L.D, fold (height V) N (x-b.val.1) := by
  rw [ENNReal.tsum_prod (f := fun b q => volume (L.cut V x (b,q))),tsum_fintype]
  apply Finset.sum_congr rfl
  intro b _
  rw [ENNReal.tsum_prod (f := fun n k => volume (L.cut V x (b,n,k)))]
  apply tsum_congr
  intro n
  exact windows (hv.preimage (measurable_prodMk_left (x := x-b.val.1-n*N)))
    L.tpos (b.val.2+n*L.s)

open Classical in
def Balance (f : ℝ → ENNReal) (x : ℝ) : Prop :=
  ∑ b : ↥L.D, fold f N (x-b.val.1) = if x ∈ L.U then ENNReal.ofReal L.t else 0

theorem balance (ha : Admissible Ω) (hs : L.Valid Ω)
    (hv : MeasurableSet V) (he : V =ᶠ[ae volume] Ω) :
    ∀ᵐ x ∂volume, L.Balance (height V) x := by
  classical
  filter_upwards [ae_sections (L.labels ha hs) he] with x hx
  unfold Balance
  rw [← L.sum_cut hv]
  exact account_length hx (fun _ => window_meas (hv.preimage measurable_prodMk_left) _ _ _)
    (L.cut_spec V x)

end Layer
end PlanarTiling.Strip
