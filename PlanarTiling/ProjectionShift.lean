import PlanarTiling.CountComponents

/-! A horizontal period of the projection induces a permutation
of its unbounded components and preserves its isolated columns. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

def lone (Ω : Region) (S : Set ℝ) := {b | Isolated Ω S b}

theorem lone_subset (Ω : Region) (S : Set ℝ) : lone Ω S ⊆ S :=
  fun _ hb => Isolated.mem hb

theorem Touch.shift (h : Touch Ω a b) (t : ℝ) : Touch Ω (a+t) (b+t) := by
  by_contra hn
  apply h
  filter_upwards [(measurePreserving_add_right volume t).quasiMeasurePreserving.ae
    (not_frequently.mp hn)] with x hx
  simpa only [add_sub_add_right_eq_sub] using hx

theorem Repeats.neg (h : Repeats S t) : Repeats S (-t) := by
  intro x
  simpa only [neg_add_cancel_right] using (h (x + -t)).symm

theorem Repeats.nat (h : Repeats S t) (n : ℕ) : Repeats S (n*t) := by
  intro x
  simpa only [Int.cast_natCast] using h.int x (n:ℤ)

theorem shift_path (h : Repeats S t) (he : ReflTransGen (Edge Ω S) a b) :
    ReflTransGen (Edge Ω S) (a+t) (b+t) := by
  induction he with
  | refl => exact .refl
  | tail _ ht ih => exact .tail ih ⟨(h _).mp ht.1,(h _).mp ht.2.1,ht.2.2.shift t⟩

theorem shift_component (h : Repeats S t) (a b : ℝ) :
    b+t ∈ component Ω S (a+t) ↔ b ∈ component Ω S a := by
  constructor
  · intro he
    refine ⟨(h _).mpr he.1,?_⟩
    simpa only [add_neg_cancel_right] using shift_path h.neg he.2
  exact fun he => ⟨(h _).mp he.1,shift_path h he.2⟩

theorem shift_lone (h : Repeats S t) (hi : Isolated Ω S b) : Isolated Ω S (b+t) := by
  refine ⟨singleton_subset_iff.mpr ((h b).mp hi.mem),?_⟩
  intro x hx y hy he
  rw [show x = b+t from hx] at he
  have hy' := (h.neg y).mp hy
  have he' := he.shift (-t)
  rw [add_neg_cancel_right] at he'
  have eq : y+-t = b := hi.2 _ (mem_singleton _) _ hy' he'
  exact show y = b+t by rw [← eq,neg_add_cancel_right]

theorem lone_period (h : Repeats S t) (Ω : Region) : Repeats (lone Ω S) t := by
  intro b
  exact ⟨shift_lone h,fun hx => by simpa only [add_neg_cancel_right] using shift_lone h.neg hx⟩

theorem shifted_long (h : Repeats S t) (he : Long (component Ω S a)) :
    Long (component Ω S (a+t)) := by
  constructor
  · intro x
    obtain ⟨y,hy,hz⟩ := he.1 (x-t)
    exact ⟨y+t,(shift_component h a y).mpr hy,by linarith⟩
  intro x
  obtain ⟨y,hy,hz⟩ := he.2 (x-t)
  exact ⟨y+t,(shift_component h a y).mpr hy,by linarith⟩

end PlanarTiling.Project
