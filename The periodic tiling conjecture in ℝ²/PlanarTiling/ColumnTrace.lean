import PlanarTiling.FullTemplates

/-! The pointwise, unprojected incidences of the column measures in Section 3.
The extra horizontal coordinate is a left edge, not an interval. -/
noncomputable section
namespace PlanarTiling.Splice
open PlanarTiling
open Set MeasureTheory Masks Function Mixed Cycle Corner Filter Topology
open scoped Pointwise
variable {Λ : Region} {x y : ℝ} {p q u v : Plane}
variable {t s : Bool} {a b : Plane}

def Hits (t : Bool) (x y : ℝ) (n : Col t) (a : Plane) : Prop :=
  x = a.1 + n.val ∧ y - a.2 ∈ sectionBand t n.val

def Trace (Λ : Region) (t : Bool) (x y : ℝ) : Prop :=
  ∃ n : Col t, ∃ a ∈ Λ, Hits t x y n a

theorem cut_start (t : Bool) : xl0 t ∈ cut t := by
  cases t
  · exact ⟨le_rfl,alpha_range.1⟩
  · exact ⟨le_rfl,alpha_range.2⟩

theorem Hits.in_slab {n : Col t} (h : Hits t x y n a) {w : ℝ} (hw : w ∈ cut t) :
    ((x+w,y):Plane) - a ∈ slab t n.val := by
  rw [slab_mem,Prod.fst_sub,Prod.snd_sub]
  exact ⟨by simpa only [show x+w-a.1-n.val = w by linarith [h.1]] using hw,
    (sectionBand_iff ..).mp h.2⟩

theorem Hits.in_star {n : Col t} (h : Hits t x y n a) {w : ℝ} (hw : w ∈ cut t) :
    ((x+w,y):Plane) - a ∈ starTile :=
  ⟨t,n.val,Col.mem n,(slab_mem ..).mp (h.in_slab hw)⟩

theorem hits_unique (hc : Covers starTile Λ) {n m : Col t} (ha : a ∈ Λ) (hb : b ∈ Λ)
    (h : Hits t x y n a) (k : Hits t x y m b) : a = b ∧ n = m := by
  have he := (at_every_point star_admissible star_rectangles hc (x+xl0 t,y)).unique
    ⟨ha,h.in_star (cut_start t)⟩ ⟨hb,k.in_star (cut_start t)⟩
  subst b
  exact ⟨rfl,Subtype.ext (slab_unique (h.in_slab (cut_start t)) (k.in_slab (cut_start t))).1⟩

def HitPiece (Λ : Region) (t : Bool) (x y : ℝ) (i : Col t × Bool) : Prop :=
  ∃ a ∈ Λ, x = a.1 + i.1.val ∧ y - a.2 ∈ piece t i.1.val i.2

theorem into_band {n : ℕ} {j : Bool} (h : y ∈ piece t n j) :
    y ∈ sectionBand t n := by
  cases j
  · exact Or.inl h
  · exact Or.inr h

theorem hit_piece_iff :
    Trace Λ t x y ↔ ∃ i, HitPiece Λ t x y i := by
  constructor
  · rintro ⟨n,a,ha,he,h|h⟩
    · exact ⟨(n,false),a,ha,he,h⟩
    · exact ⟨(n,true),a,ha,he,h⟩
  rintro ⟨⟨n,j⟩,a,ha,he,h⟩
  exact ⟨n,a,ha,he,into_band h⟩

theorem hit_piece_unique (hc : Covers starTile Λ) {i j : Col t × Bool}
    (h : HitPiece Λ t x y i) (k : HitPiece Λ t x y j) : i = j := by
  obtain ⟨n,l⟩ := i
  obtain ⟨m,r⟩ := j
  obtain ⟨a,ha,he,hp⟩ := h
  obtain ⟨b,hb,hf,hq⟩ := k
  obtain ⟨rfl,rfl⟩ := hits_unique (x := x) (y := y) (n := n) (m := m) hc ha hb
    ⟨he,into_band hp⟩ ⟨hf,into_band hq⟩
  have hd := disjoint_left.mp (piece_disj t n.val (Col.le n))
  cases l <;> cases r
  · rfl
  · exact (hd hp hq).elim
  · exact (hd hq hp).elim
  · rfl

theorem sum_exclusive {ι : Type} (s : Finset ι) (P : ι → Prop) {Q : Prop}
    (he : Q ↔ ∃ i ∈ s, P i)
    (hu : ∀ i ∈ s, ∀ j ∈ s, P i → P j → i = j) :
    bit Q = ∑ i ∈ s, bit (P i) := by
  classical
  by_cases h : Q
  · obtain ⟨i,hi,hp⟩ := he.mp h
    rw [Finset.sum_eq_single_of_mem i hi,bit_yes hp,bit_yes h]
    exact fun j hj hne => bit_no (fun hk => hne (hu j hj i hi hk hp))
  rw [bit_no h]
  exact (Finset.sum_eq_zero fun i hi => bit_no fun hp => h (he.mpr ⟨i,hi,hp⟩)).symm

theorem trace_sum (hc : Covers starTile Λ) (t : Bool) (x y : ℝ) :
    bit (Trace Λ t x y) = ∑ i, bit (HitPiece Λ t x y i) :=
  sum_exclusive _ _ (by simpa only [Finset.mem_univ,true_and] using
    (hit_piece_iff (Λ := Λ) (t := t) (x := x) (y := y)))
    (fun _ _ _ _ => hit_piece_unique hc)

end PlanarTiling.Splice
