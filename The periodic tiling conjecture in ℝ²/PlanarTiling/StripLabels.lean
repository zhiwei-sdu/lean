import PlanarTiling.VerticalWindow
import PlanarTiling.Indexed
import PlanarTiling.Convolution

/-! Labels for a periodic component of a strip tiling. Existence and
uniqueness are separate because a point off the target has no label. -/
noncomputable section
namespace PlanarTiling.Strip
open Set Function MeasureTheory Shift

def Accounts {ι : Type*} (Ω : Region) (U : Set ℝ) (c : ι → Plane) (x : Plane) : Prop :=
  (x.1 ∈ U ↔ ∃ i, x - c i ∈ Ω) ∧ (∀ i j, x - c i ∈ Ω → x - c j ∈ Ω → i = j)

theorem conv_void {Ω A : Region} (hb : Bornology.IsBounded Ω) (hl : LocFinite A)
    {x a : Plane} (he : conv (lamp Ω) (lamp A) x = 0) (hm : a ∈ A) : x-a ∉ Ω := by
  classical
  intro hx
  let b := fun z => lamp A z * lamp Ω (x-z)
  have hf : (support b).Finite := conv_finite (F := lamp Ω) (M := lamp A)
    (by rwa [lamp_support]) (by rwa [lamp_support]) x
  have h1 : b a = 1 := by simp only [b,lamp_on hm,lamp_on hx,one_mul]
  have hz (z) : 0 ≤ b z := by
    rcases lamp_binary A z with h|h <;> rcases lamp_binary Ω (x-z) with g|g <;>
      simp [b,h,g]
  change ∑ᶠ z, b z = 0 at he
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset)
    (fun _ hz => hf.mem_toFinset.mpr hz)] at he
  have hi := Finset.single_le_sum (f := b) (fun z _ => hz z)
    (hf.mem_toFinset.mpr (show a ∈ support b by rw [mem_support,h1]; decide))
  rw [he,h1] at hi
  exact one_ne_zero (le_antisymm hi zero_le_one)

theorem account_labels {ι : Type*} {Ω A : Region} {U : Set ℝ} {c : ι → Plane}
    (hb : Bornology.IsBounded Ω) (hl : LocFinite A)
    (he : Solves Ω (lamp A) (lamp (strip U))) (hi : Injective c)
    (hr : range c = A) : ∀ᵐ x ∂volume, Accounts Ω U c x := by
  have hm (i) : c i ∈ A := hr ▸ mem_range_self i
  filter_upwards [he] with x hx
  by_cases h : x.1 ∈ U
  · rw [lamp_on (show x ∈ strip U from h)] at hx
    obtain ⟨a,⟨ha,ha'⟩,hu⟩ := conv_unique hx
    obtain ⟨i,rfl⟩ := hr.symm ▸ ha
    exact ⟨⟨fun _ => ⟨i,ha'⟩,fun _ => h⟩,fun j k hj hk =>
      hi ((hu _ ⟨hm j,hj⟩).trans (hu _ ⟨hm k,hk⟩).symm)⟩
  · rw [lamp_off (show x ∉ strip U from h)] at hx
    have hn (i) := conv_void hb hl hx (hm i)
    exact ⟨⟨fun e => (h e).elim,fun ⟨i,hi⟩ => (hn i hi).elim⟩,
      fun i _ hu => (hn i hu).elim⟩

structure Layer (N : ℝ) where
  A : Region
  U : Set ℝ
  t : ℝ
  s : ℝ
  Npos : 0 < N
  tpos : 0 < t
  loc : LocFinite A
  vert : Period A (0,t)
  side : Period A (N,s)

namespace Layer
variable {N : ℝ} (L : Layer N)

def D : Region := L.A ∩ domain (0,L.t) (N,L.s)

instance repFin : Fintype ↥L.D :=
  (L.loc _ (domain_bdd _ _)).fintype

def node (i : ↥L.D × ℤ × ℤ) : Plane :=
  i.1.val + i.2.2 • ((0,L.t) : Plane) + i.2.1 • ((N,L.s) : Plane)

theorem independent : det (0,L.t) (N,L.s) ≠ 0 := by
  simp [det,L.tpos.ne',L.Npos.ne']

theorem unique : Injective L.node := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ he
  obtain ⟨e,e1,e2⟩ := domain_unique L.independent i.property.2 j.property.2
    (a := b) (b := a) (c := d) (d := c) he
  rw [Subtype.ext e,e1,e2]

theorem points : range L.node = L.A := by
  apply Subset.antisymm
  · rintro _ ⟨⟨i,a,b⟩,rfl⟩
    exact ((L.side.int_mul a) _).mp (((L.vert.int_mul b) _).mp i.property.1)
  · intro x hx
    obtain ⟨y,hy,a,b,he⟩ := domain_rep L.independent L.vert L.side hx
    exact ⟨(⟨y,hy⟩,b,a),he⟩

def Valid (Ω : Region) : Prop := Solves Ω (lamp L.A) (lamp (strip L.U))

theorem labels {Ω : Region} (ha : Admissible Ω) (hs : L.Valid Ω) :
    ∀ᵐ x ∂volume, Accounts Ω L.U L.node x :=
  account_labels ha.1 L.loc hs L.unique L.points

end Layer
end PlanarTiling.Strip
