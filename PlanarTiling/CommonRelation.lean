import PlanarTiling.WrappedMode
import PlanarTiling.RowTransfer
import PlanarTiling.PhaseCircle

/-! On each bounded window, a fixed nontrivial complex relation holds
for a filter of dilates, with the offsets reduced to one period. -/
noncomputable section
namespace PlanarTiling.Frequency
open Set Function Filter Topology MeasureTheory
open scoped Pointwise
variable {I : Type} [Fintype I] {K : Type} [Field K]
variable {R : Subalgebra ℤ ℂ} {F : ℝ → ℂ} {b : I → ℝ} {a : I → ℂ}
    {h : ℝ} {z c : ℂ} {i : I}
open Cycle

theorem finite_choice {X : Type} {S : Set X} (hs : S.Finite) {P : ℕ → X → Prop}
    (h : ∀ n, ∃ u ∈ S, P n u) : ∃ u ∈ S, ∀ᶠ n in (tailU : Filter ℕ), P n u := by
  by_contra! hn
  have ht : ∀ᶠ n in (tailU : Filter ℕ), ∀ u ∈ S, ¬ P n u :=
    hs.eventually_all.mpr fun u hu => Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (hn u hu))
  obtain ⟨n,he⟩ := ht.exists
  obtain ⟨u,hu,hp⟩ := h n
  exact he u hu hp

def row (v : I → ℂ) (j : Option I) : ℂ := j.elim 1 v

theorem row_reduction (φ : R →+* K) (v : I → ℂ) (w : I → K) (d : K)
    (he : ∑ j, red φ (v j) * w j = d) :
    ∑ j, red φ (row v j) * j.elim (-d) w = 0 := by
  rw [Fintype.sum_option]
  change red φ 1 * -d + ∑ j, red φ (v j) * w j = 0
  rw [he,red_one,one_mul,neg_add_cancel]

theorem common_relation (hh : 0 < h) (hf : Mode F h z) (hz : z ≠ 0)
    (hp : Palette F) (hn : a i ≠ 0)
    (he : ∀ᵐ x ∂volume, ∑ j, a j * F (x+b j) = c)
    {W : Set ℝ} (hw : Bornology.IsBounded W) :
    ∃ (p : ℕ) (v : I → ℂ) (d : ℂ), p.Prime ∧ v i ≠ 0 ∧
      ∀ᶠ k in (tailU : Filter ℕ), ∀ᵐ x ∂volume, x ∈ W →
        ∑ j, F (x+slide h p k b j) * v j = d := by
  let U := insert 1 (F '' (W + Ico 0 h))
  have hU : U.Finite := (hp _ (hw.add (isCompact_Icc.isBounded.subset Ico_subset_Icc_self))).insert _
  let T := {r : Option I → ℂ | ∀ j, r j ∈ U}
  have ht : T.Finite := Set.Finite.pi' fun _ => hU
  obtain ⟨S,A,hs,hA,htf⟩ := transfer_rows T ht (some i)
  let B := insert z (insert z⁻¹ (insert (a i)⁻¹ (S ∪ range a ∪ F '' Ico 0 h)))
  have hb : B.Finite :=
    (((((hs.union (finite_range _)).union (hp _ (isCompact_Icc.isBounded.subset Ico_subset_Icc_self))).insert _).insert _).insert _)
  obtain ⟨R,hR,K,inst,p,hp',hc,⟨φ⟩⟩ := residue_field B hb
  simp only [B,insert_subset_iff,union_subset_iff,range_subset_iff] at hR
  obtain ⟨hm,hi,hu,⟨hs',ha⟩,hr⟩ := hR
  let u := fun k (x : ℝ) => row fun j => F (x+slide h p k b j)
  have ht' (k : ℕ) (x : ℝ) (hx : x ∈ W) : u k x ∈ T := by
    rintro (_ | j)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (mem_image_of_mem F (add_mem_add hx (wrap_in hh _)))
  have hx (k : ℕ) : ∃ f ∈ A, f (some i) ≠ 0 ∧ ∀ᵐ x ∂volume, x ∈ W →
      ∑ j, u k x j * f j = 0 := by
    obtain ⟨d,w,hn',he'⟩ := fold_relation φ p ha hh hf hz hm hi hr hn hu he k
    exact htf R hs' K φ W (u k) (ht' k) (fun j => j.elim (-d) w) hn'
      (he'.mono fun _ h' _ => row_reduction φ _ w d h')
  obtain ⟨f,_,hf'⟩ := finite_choice hA hx
  refine ⟨p,fun j => f (some j),-f none,hp'.out,hf'.exists.choose_spec.1,?_⟩
  filter_upwards [hf'] with k hk
  filter_upwards [hk.2] with x hx' hxw
  have eq := hx' hxw
  rw [Fintype.sum_option] at eq
  change 1 * f none + ∑ j, F (x+slide h p k b j) * f (some j) = 0 at eq
  rw [one_mul] at eq
  exact eq_neg_of_add_eq_zero_right eq

end PlanarTiling.Frequency
