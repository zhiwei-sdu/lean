import PlanarTiling.SystemPeriod
import PlanarTiling.PatchHull

/-! Vague convergence on locally finite integer point measures:
pointwise convergence of integrals against all continuous compactly
supported real test functions. The integrals are finite sums. -/
noncomputable section
namespace PlanarTiling.Vague
open Set Function Metric Filter Topology MeasureTheory Shift Sites
open scoped Pointwise
variable {A B Ω : Region} {p q : Plane} {r : ℝ}
variable {f g : Config} {X : Type*} {l : Filter X} {C : X → Region}
  {m : X → ↥A → Plane} {u : Ultrafilter X}

abbrev Test := {φ : Plane → ℝ // Continuous φ ∧ HasCompactSupport φ}
abbrev Data := Test → ℝ

def read (f : Config) : Data := fun φ => ∑ᶠ z, (f z:ℝ) * φ.val z
def count (A : Region) := read (lamp A)

theorem Test.bounded (φ : Test) : Bornology.IsBounded (support φ.val) :=
  φ.property.2.isCompact.isBounded.subset (subset_tsupport _)

theorem isolate (hl : LocFinite A) (p : Plane) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, dist x p < r → x = p := by
  have hf := (hl (ball p 1) isBounded_ball).diff (t := {p})
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hf.isClosed.isOpen_compl.mem_nhds
    (show p ∈ ((A ∩ ball p 1) \ {p})ᶜ from fun hx => hx.2 rfl))
  refine ⟨min r 1,lt_min hr one_pos,?_⟩
  intro x hx hd
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  exact by_contra fun hn => he (mem_ball.mpr h₁) ⟨⟨hx,h₂⟩,hn⟩

theorem test_at (p : Plane) (hr : 0 < r) :
    ∃ φ : Test, φ.val p = 1 ∧ support φ.val ⊆ ball p r := by
  let w := fun x => max 0 (1 - dist x p / r)
  have hc : Continuous w :=
    continuous_const.max (continuous_const.sub ((continuous_id'.dist continuous_const).div_const _))
  have hs : support w ⊆ ball p r := by
    intro x hx
    by_contra hn
    have h : 1 ≤ dist x p / r := (le_div_iff₀ hr).mpr (by simpa using not_lt.mp hn)
    exact hx (max_eq_left (sub_nonpos.mpr h))
  exact ⟨⟨w,hc,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
    (hs.trans ball_subset_closedBall)⟩,by simp [w],hs⟩

theorem read_at (hs : support f ⊆ A) (φ : Test) (hp : φ.val p = 1)
    (he : ∀ x ∈ A, x ∈ support φ.val → x = p) : read f φ = f p := by
  rw [read,finsum_eq_single _ p,hp,mul_one]
  exact fun x hn => by_contra fun hh => hn (he x
    (hs (by_contra fun h => left_ne_zero_of_mul hh (by rw [notMem_support.mp h,Int.cast_zero])))
    (right_ne_zero_of_mul hh))

theorem read_injective (hf : LocFinite (support f)) (hg : LocFinite (support g))
    (he : read f = read g) : f = g := by
  funext p
  obtain ⟨r,hr,hd⟩ := isolate (hf.union hg) p
  obtain ⟨φ,hp,hs⟩ := test_at p hr
  have h := congrFun he φ
  have hu := fun x hx h => hd x hx (hs h)
  rw [read_at subset_union_left φ hp hu,read_at subset_union_right φ hp hu] at h
  exact Int.cast_injective h

theorem count_injective (ha : LocFinite A) (hb : LocFinite B) (he : count A = count B) :
    A = B := by
  have eq : lamp A = lamp B := read_injective (by rwa [lamp_support]) (by rwa [lamp_support]) he
  rw [← lamp_support A,eq,lamp_support]

end PlanarTiling.Vague
