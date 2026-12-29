import PlanarTiling.CrossWindow

/-! A direct mass transport on the integers. Each mark on the left
chooses a unique label on the right, changing the level by the column.
The reverse tiling equation recovers the label and the level. -/
noncomputable section
namespace PlanarTiling.Rates
open MeasureTheory Filter Dilate
variable {I : Type} {B : Rates I} {D : I → Type} [∀ i, Fintype (D i)]
    {d : ∀ i, D i → Plane} {Ω : Region}

theorem match_le (hb : Bornology.IsBounded Ω) (i j : I) (x : Plane)
    (hv : ∀ (a : D i) (k : ℤ), x-d i a ∈ B.strip d Ω j →
      x-d i a-k • (B.v j-B.v i) ∈ B.strip d Ω j)
    (hw : ∀ (b : D j) (l : ℤ), x-d j b-l • (B.v j-B.v i) ∈ B.strip d Ω i →
      x-d j b ∈ B.strip d Ω i)
    (hu : ∀ (b : D j) (l : ℤ), ∃! q, x-d j b-l • (B.v j-B.v i)-B.points d q ∈ Ω) :
    count (d i) (bit (B.strip d Ω j)) x ≤ count (d j) (bit (B.strip d Ω i)) x := by
  classical
  let A := {a : D i // x-d i a ∈ B.strip d Ω j}
  let C := {b : D j // x-d j b ∈ B.strip d Ω i}
  let t := B.v j-B.v i
  have ht (q : A × ℤ) : ∃ (b : D j) (z : ℤ × ℤ),
      x-d i q.1.val-q.2 • t-B.points d (⟨j,b⟩,z) ∈ Ω := by
    obtain ⟨b,hb'⟩ := hv _ q.2 q.1.property
    exact ⟨b,(B.at_label d _ _ _).mp hb'⟩
  choose b z hz using ht
  have hs (q : A × ℤ) :
      x-d j (b q)-(q.2+(z q).2) • t-B.points d (⟨i,q.1.val⟩,z q) ∈ Ω := by
    unfold t
    rw [← B.swap_match]
    exact hz q
  have hb' (q : A × ℤ) : x-d j (b q) ∈ B.strip d Ω i :=
    hw _ (q.2+(z q).2) ⟨q.1.val,(B.at_label d _ _ _).mpr ⟨z q,hs q⟩⟩
  let f : A × ℤ → C × ℤ := fun q => (⟨b q,hb' q⟩,q.2+(z q).2)
  have hi : Function.Injective f := by
    intro q p eq
    have eb : b q = b p := congrArg (fun a : C × ℤ => a.1.val) eq
    have el : q.2+(z q).2 = p.2+(z p).2 := congrArg Prod.snd eq
    have hp := hs p
    rw [← eb,← el] at hp
    have e : ((⟨i,q.1.val⟩ : Label D),z q) = ((⟨i,p.1.val⟩ : Label D),z p) :=
      (hu (b q) (q.2+(z q).2)).unique (hs q) hp
    have ez : z q = z p := congrArg Prod.snd e
    have ea : q.1.val = p.1.val :=
      eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst e)).2
    rw [ez] at el
    exact Prod.ext (Subtype.ext ea) (add_right_cancel el)
  obtain ⟨r,hr⟩ := B.level_bound d hb x i j
  rw [count_card,count_card]
  apply line_capacity f hi r
  intro q
  change -(r:ℤ) ≤ q.2+(z q).2-q.2 ∧ q.2+(z q).2-q.2 ≤ r
  rw [add_sub_cancel_left]
  exact hr _ _ _ _ (hz q)

variable [Fintype I]

theorem match_ae (ha : Admissible Ω) (h : Indexed Ω (B.points d)) (i j : I) :
    ∀ᵐ x ∂volume, count (d i) (bit (B.strip d Ω j)) x ≤
      count (d j) (bit (B.strip d Ω i)) x := by
  let t := B.v j-B.v i
  have e (k : ℤ) : k • t = ((k:ℝ)*(B.s j-B.s i)) • B.u := by
    simp only [t,v,add_sub_add_left_eq_sub,sub_smul,mul_smul,Int.cast_smul_eq_zsmul]
  have hw (r : I) : ∀ᵐ x ∂volume, ∀ a : D r, ∀ k : ℤ, ∀ s,
      x-d r a ∈ B.strip d Ω s ↔ x-d r a-k • t ∈ B.strip d Ω s := by
    simp only [ae_all_iff]
    intro a k s
    rw [e]
    exact ((plane_translate _).quasiMeasurePreserving.ae
      (invariant_strips ha.2.1 (B.select_of_indexed d h) _)).mono (fun _ he => he s)
  have hu : ∀ᵐ x ∂volume, ∀ b : D j, ∀ l : ℤ, ∃! q,
      x-d j b-l • t-B.points d q ∈ Ω := by
    simp only [ae_all_iff]
    intro b l
    exact (plane_translate _).quasiMeasurePreserving.ae
      ((plane_translate _).quasiMeasurePreserving.ae h)
  filter_upwards [hw i,hw j,hu] with x hi hj hx
  exact match_le ha.1 i j x (fun a k => (hi a k j).mp) (fun b k => (hj b k i).mpr) hx

theorem balance (ha : Admissible Ω) (h : Indexed Ω (B.points d)) :
    BalancedAE d (fun i => bit (B.layer Ω i)) := by
  have hs := B.select_of_indexed d h
  have he (i j : I) : ∀ᵐ x ∂volume,
      count (d i) (count (d j) (bit (B.layer Ω j))) x =
      count (d i) (bit (B.strip d Ω j)) x := by
    have hp : ∀ᵐ x ∂volume, ∀ a : D i, count (d j) (bit (B.layer Ω j)) (x-d i a) =
        bit (B.strip d Ω j) (x-d i a) :=
      ae_all_iff.mpr fun a => (plane_translate _).quasiMeasurePreserving.ae (strip_count hs j)
    filter_upwards [hp] with x hx
    exact Finset.sum_congr rfl fun a _ => hx a
  have hm : ∀ᵐ x ∂volume, ∀ i j,
      count (d i) (count (d j) (bit (B.layer Ω j))) x =
      count (d j) (count (d i) (bit (B.layer Ω i))) x := by
    simp only [ae_all_iff]
    intro i j
    filter_upwards [he i j,he j i,match_ae ha h i j,match_ae ha h j i] with x h₁ h₂ h₃ h₄
    exact h₁.trans ((le_antisymm h₃ h₄).trans h₂.symm)
  filter_upwards [hm,(B.select_count d Ω).mp hs] with x hx hy
  exact ⟨fun i => bit_le _ _,hy,hx⟩

end PlanarTiling.Rates
