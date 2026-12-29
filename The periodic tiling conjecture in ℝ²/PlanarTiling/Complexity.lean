import PlanarTiling.Local

/-! Local finiteness for sets and sets of differences. The latter is the
usual finite local complexity condition for translational tilings. -/
noncomputable section
namespace PlanarTiling
open Set Metric
open scoped Pointwise

def LocFinite {G : Type*} [MetricSpace G] (S : Set G) : Prop :=
  ∀ W : Set G, Bornology.IsBounded W → (S ∩ W).Finite

def FLC {G : Type*} [NormedAddCommGroup G] (S : Set G) : Prop := LocFinite (S - S)

section
variable {G : Type*} [MetricSpace G] {S T : Set G}

theorem LocFinite.mono (h : LocFinite S) (he : T ⊆ S) : LocFinite T :=
  fun W hW => (h W hW).subset (inter_subset_inter_left _ he)

theorem LocFinite.union (h : LocFinite S) (k : LocFinite T) : LocFinite (S ∪ T) := by
  intro W hw
  rw [union_inter_distrib_right]
  exact (h _ hw).union (k _ hw)

theorem LocFinite.countable (h : LocFinite S) : S.Countable := by
  rcases S.eq_empty_or_nonempty with he|⟨x,_⟩
  · simp [he]
  have hc (n : ℕ) := (h (ball x n) isBounded_ball).countable
  apply (countable_iUnion hc).mono
  intro y hy
  obtain ⟨n,hn⟩ := exists_nat_gt (dist y x)
  exact mem_iUnion.mpr ⟨n,hy,hn⟩

end
section
variable {G : Type*} [NormedAddCommGroup G] {S T : Set G}

theorem FLC.mono (h : FLC S) (he : T ⊆ S) : FLC T :=
  LocFinite.mono h (Set.sub_subset_sub he he)

theorem FLC.localfinite (h : FLC S) : LocFinite S := by
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he,LocFinite]
  intro W hw
  have hf := h (W - {x}) (hw.sub (finite_singleton x).isBounded)
  apply (hf.image (fun y => y+x)).subset
  intro y hy
  exact ⟨y-x,⟨sub_mem_sub hy.1 hx,sub_mem_sub hy.2 (mem_singleton x)⟩,sub_add_cancel _ _⟩

theorem LocFinite.add_finite (h : LocFinite S) (ht : T.Finite) : LocFinite (S + T) := by
  intro W hw
  apply (ht.biUnion (t := fun t => (fun y => y+t) '' (S ∩ (W-{t})))
    (fun t _ => (h _ (hw.sub (finite_singleton t).isBounded)).image _)).subset
  rintro _ ⟨⟨y,hy,t,ht',rfl⟩,hw'⟩
  exact mem_biUnion ht' ⟨y,⟨hy,⟨y+t,hw',t,mem_singleton _,add_sub_cancel_right _ _⟩⟩,rfl⟩

theorem FLC.add_finite (h : FLC S) (ht : T.Finite) : FLC (S + T) := by
  apply (LocFinite.add_finite h (ht.sub ht)).mono
  rintro _ ⟨_,⟨a,ha,b,hb,rfl⟩,_,⟨c,hc,d,hd,rfl⟩,rfl⟩
  exact ⟨_,sub_mem_sub ha hc,_,sub_mem_sub hb hd,sub_add_sub_comm a c b d⟩

theorem FLC.translate (h : FLC S) (x : G) : FLC ((fun y => y+x) '' S) := by
  apply (h.add_finite (finite_singleton x)).mono
  rintro _ ⟨y,hy,rfl⟩
  exact add_mem_add hy (mem_singleton x)

end

theorem Covers.locFinite {Ω Λ : Region} (h : Covers Ω Λ) (ha : Admissible Ω) :
    LocFinite Λ := fun _ hw => centers_finite ha h hw

end PlanarTiling
