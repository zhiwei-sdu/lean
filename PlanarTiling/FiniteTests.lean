import PlanarTiling.ShiftSystem
import PlanarTiling.Patches

/-! Compactness on a finite alphabet converts a global elimination
identity into finitely many tests. The finite test set will later
consist of sequences of shifts converging to zero. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter Equiv
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]

def RowTest (v : I → I → G) (F : I → G → ℤ) (s : Finset G) : Prop :=
  ∀ x ∈ s, ∀ i, ∑ j, F j (x+v i j) = ∑ j, F j (v i j)

theorem finite_tests (v : I → I → G) (k : I) (u : G) (B : ℕ) :
    ∃ s : Finset G, ∀ F : I → G → ℤ, (∀ i x, (F i x).natAbs ≤ B) →
      RowTest v F s → act (differences Finset.univ (permStep B v u)) (F k) 0 = 0 := by
  classical
  by_contra! hn
  choose H hb hh hne using hn
  let l := Ultrafilter.of (atTop : Filter (Finset G))
  have hex (i : I) (x : G) : ∃ z, ∀ᶠ s in (l : Filter (Finset G)), H s i x = z := by
    apply eventually_constant (finite_Icc (-(B:ℤ)) (B:ℤ))
    intro s
    have := hb s i x
    rw [mem_Icc]
    omega
  choose F he using hex
  have hF (i x) : (F i x).natAbs ≤ B := by
    obtain ⟨s,hs⟩ := (he i x).exists
    rw [← hs]
    exact hb _ _ _
  have ht (i x) : ∑ j, F j (x+v i j) = ∑ j, F j (v i j) := by
    have hmem : ∀ᶠ s in (l : Filter (Finset G)), x ∈ s :=
      (eventually_ge_atTop ({x} : Finset G)).filter_mono (Ultrafilter.of_le _) |>.mono
        (fun s hs => hs (Finset.mem_singleton_self x))
    obtain ⟨s,hs,hx,hy⟩ := (hmem.and
      ((eventually_all.mpr (fun j => he j (x+v i j))).and
        (eventually_all.mpr (fun j => he j (v i j))))).exists
    simpa only [hx,hy] using hh s x hs i
  let D := differences Finset.univ (permStep B v u)
  have hz : act D (F k) 0 = 0 := congrFun (all_differences v F hF _ ht k u) 0
  obtain ⟨s,hs⟩ := (D.support.eventually_all.mpr
    (fun x _ => he k (0+x))).exists
  apply hne s
  change act D (H s k) 0 = 0
  rw [← hz,as_sum,as_sum]
  exact Finset.sum_congr rfl (fun x hx => congrArg (D x * ·) (hs x hx))

end PlanarTiling.Shift
