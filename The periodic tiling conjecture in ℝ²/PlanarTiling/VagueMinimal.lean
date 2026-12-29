import PlanarTiling.VagueCompact

/-! The FLC integer hull is a compact orbit closure. Minimality in
the vague topology is equivalent to minimality in the patch model. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}

theorem hull_compact (hf : FLC (support f)) (hb : Limited f) :
    IsCompact (hull f) := by
  have h (φ : Test) : ∃ M : ℝ, ∀ p, |read (move f p) φ| ≤ M := by
    by_contra! hn
    choose v hv using fun n : ℕ => hn (n:ℝ)
    obtain ⟨g,_,hg⟩ := orbit_limit hf hb tailU v
    have ht := (tendsto_pi_nhds.mp hg φ).abs
    obtain ⟨N,hN⟩ := exists_nat_gt (|read g φ| + 1)
    obtain ⟨n,he,hle⟩ := ((ht.eventually (gt_mem_nhds
      (show |read g φ| < (N:ℝ) by linarith))).and
        ((eventually_ge_atTop N).filter_mono tailU_le)).exists
    exact he.not_ge ((Nat.cast_le.mpr hle).trans (hv n).le)
  choose M hm using h
  let W := fun φ => Icc (-M φ) (M φ)
  have hk : IsCompact {z : Data | ∀ φ, z φ ∈ W φ} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨p,rfl⟩ φ
  exact abs_le.mp (hm φ p)

theorem hull_self (f : Config) : read f ∈ hull f := copy_into (LocalCopy.refl _)

def Minimal (f : Config) : Prop :=
  ∀ g, LocFinite (support g) → read g ∈ hull f → hull g = hull f

theorem minimal_iff (hf : FLC (support f)) (hb : Limited f) :
    Minimal f ↔ MinimalHull f := by
  constructor
  · intro hm g hg
    have h := hg.finite hf
    apply (into_iff_copy h (hg.bounded hb) hf.localfinite).mp
    rw [hm _ h.localfinite (copy_into hg)]
    exact hull_self f
  intro hm g hl hg
  have h := (into_iff_copy hf hb hl).mp hg
  rw [hull_as_copies (h.finite hf) (h.bounded hb),hull_as_copies hf hb]
  congr 1
  ext k
  exact ⟨fun hk => LocalCopy.trans hk h,fun hk => LocalCopy.trans hk (hm g h)⟩

theorem vague_patch (hf : FLC (support f)) (hb : Limited f) :
    hull f = read '' patchHull f := by
  rw [hull_as_copies hf hb]
  congr 1
  ext
  exact mem_patchHull.symm

theorem lemma91 (hf : FLC (support f)) (hb : Limited f) (hn : f ≠ 0) (ha : Admissible Ω) :
    ((∀ᵐ x ∂volume, conv (lamp Ω) f x = 0) →
      (∃ H : Pol, H ≠ 0 ∧ act H f = 0) ∧ ProductZero f) ∧
    (ProductZero f → Minimal f → Structured f) := by
  refine ⟨?_,fun hp hm => minimal_dichotomy ((minimal_iff hf hb).mp hm) hf hb hn hp⟩
  intro he
  obtain ⟨B,hB⟩ := hb
  exact ⟨signed_annihilator ha hf he,signed_differences ha hf hB he⟩

end PlanarTiling.Vague
