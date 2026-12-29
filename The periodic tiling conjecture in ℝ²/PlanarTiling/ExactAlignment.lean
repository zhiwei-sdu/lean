import PlanarTiling.ActiveColors

/-! Exact transverse alignment in the last paragraph of Lemma 7.1.
The active groups can be tested on any fixed open interval.
Displacements within each such group eventually agree exactly. -/
noncomputable section
namespace PlanarTiling.Shift
open Set MeasureTheory Filter Function Topology
variable {X I : Type*} [Fintype I] {F : I → ℝ → ℤ} {W : Set ℝ} {l : Filter X}

theorem exact_alignment (hw : IsOpen W) (ht : IsPreconnected W)
    (hm : ∀ i, Measurable (F i)) {B : ℕ} (hb : ∀ i x, (F i x).natAbs ≤ B)
    {h : X → I → ℝ} (hlim : ∀ i, Tendsto (fun n => h n i) l (𝓝 0))
    (c : X → ℤ)
    (hs : ∀ᶠ n in l, ∀ᵐ x ∂volume, x ∈ W → ∑ i, F i (x+h n i) = c n)
    {i j : I} (hi : Active F W i) (hj : Active F W j) :
    ∀ᶠ n in l, h n i = h n j := by
  classical
  letI : Nonempty I := ⟨i⟩
  by_contra he
  have hf : ∃ᶠ n in l, h n i ≠ h n j := not_eventually.mp he
  let l' := l ⊓ 𝓟 {n | h n i ≠ h n j}
  letI : l'.NeBot := frequently_iff_neBot.mp hf
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le l'
  have hu₁ : (u : Filter X) ≤ l := hu.trans inf_le_left
  have hu₂ : ∀ᶠ n in (u : Filter X), h n i ≠ h n j :=
    le_principal_iff.mp (hu.trans inf_le_right)
  let rep := fun n k => invFun (h n) (h n k)
  obtain ⟨r,hr⟩ := eventually_constant (finite_univ : (univ : Set (I → I)).Finite)
    u rep (fun _ => mem_univ _)
  let g : I → ↥(range r) := fun k => ⟨r k,mem_range_self _⟩
  let w := fun n (a : ↥(range r)) => h n a.val
  have heq : ∀ᶠ n in (u : Filter X), ∀ k, w n (g k) = h n k := by
    filter_upwards [hr] with n hn k
    change h n (r k) = h n k
    rw [← hn]
    exact invFun_eq ⟨k,rfl⟩
  have hin : ∀ᶠ n in (u : Filter X), Injective (w n) := by
    filter_upwards [hr,heq] with n hn hn'
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ hab
    change w n (g a) = w n (g b) at hab
    rw [hn',hn'] at hab
    apply Subtype.ext
    change r a = r b
    rw [← hn]
    exact congrArg (invFun (h n)) hab
  have he' := active_together hw ht hm hb c (hs.filter_mono hu₁) heq
    (fun a => (hlim a.val).mono_left hu₁) hin hi hj
  obtain ⟨n,hn,hn'⟩ := (hu₂.and heq).exists
  exact hn (by rw [← hn' i,← hn' j,he'])

end PlanarTiling.Shift
