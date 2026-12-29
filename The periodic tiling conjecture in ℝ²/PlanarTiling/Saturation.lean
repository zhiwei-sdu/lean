import PlanarTiling.Local
import PlanarTiling.Dilate

/-! Lifting almost-everywhere identities to exact identities on countable
orbits, and returning the simultaneous dilation law to the plane. -/
noncomputable section
open MeasureTheory Set
namespace PlanarTiling

theorem countable_generated {G ι : Type*} [AddCommGroup G] [Countable ι] (f : ι → G) :
    Countable ↥(AddSubgroup.closure (range f)) := by
  let val := fun t : ι × ℤ => t.2 • f t.1
  let ev := fun l : List (ι × ℤ) => (l.map val).sum
  apply Set.countable_coe_iff.mpr
  apply (Set.countable_range ev).mono
  intro x hx
  change x ∈ AddSubgroup.closure (range f) at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨[(i,1)],by simp [ev,val]⟩
  | zero => exact ⟨[],by simp [ev]⟩
  | add x y _ _ ih jh =>
    obtain ⟨a,rfl⟩ := ih
    obtain ⟨b,rfl⟩ := jh
    exact ⟨a++b,by simp [ev]⟩
  | neg x hx ih =>
    clear hx
    obtain ⟨l,rfl⟩ := ih
    refine ⟨l.map (fun t => (t.1, -t.2)),?_⟩
    induction l with
    | nil => simp [ev]
    | cons t l ih =>
      simp only [ev,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,neg_add]
      simp [val]

theorem ae_orbit (H : AddSubgroup Plane) [Countable H] {p : Plane → Prop}
    (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, ∀ a : H, p (x+(a:Plane)) := by
  rw [ae_all_iff]
  intro a
  simpa only [sub_neg_eq_add] using
    (plane_translate (-(a:Plane))).quasiMeasurePreserving.ae hp

namespace Dilate
variable {ι : Type} [Fintype ι] {D : ι → Type} [∀ i, Fintype (D i)]
    {d : ∀ i, D i → Plane} {f : ι → Plane → ℕ}

/-- One common conull set enforces all equations on the orbit. -/
def BalancedAE (d : ∀ i, D i → Plane) (f : ι → Plane → ℕ) : Prop :=
  ∀ᵐ x ∂volume, (∀ i, f i x ≤ 1) ∧ (∑ i, count (d i) (f i) x = 1) ∧
    ∀ i j, count (d i) (count (d j) (f j)) x = count (d j) (count (d i) (f i)) x

theorem restrict_count {J : Type} [Fintype J] (H : AddSubgroup Plane) (b : J → H)
    (x : Plane) (g : Plane → ℕ) (u : H) :
    count b (fun a => g (x+(a:Plane))) u =
    count (fun j => (b j : Plane)) g (x+(u:Plane)) := by
  simp only [count,AddSubgroup.coe_sub,add_sub_assoc]

theorem progression_ae (h : BalancedAE d f) (k : ℕ) :
    ∀ᵐ x ∂volume, (∑ i, count (fun j => (1+k*(size D).factorial) • d i j) (f i) x) = 1 := by
  let V := fun q : Σ i, D i => d q.1 q.2
  let H := AddSubgroup.closure (range V)
  letI : Countable H := countable_generated V
  let b : ∀ i, D i → H := fun i j => ⟨d i j, AddSubgroup.subset_closure ⟨⟨i,j⟩,rfl⟩⟩
  have e (i : ι) : (fun j => (b i j : Plane)) = d i := rfl
  filter_upwards [ae_orbit H h] with x hx
  let F := fun i (a : H) => f i (x+(a:Plane))
  have hb (i : ι) : count (b i) (F i) =
      fun u : H => count (d i) (f i) (x+(u:Plane)) := funext (restrict_count H (b i) x (f i))
  have bc : Balanced b F := by
    refine ⟨fun i u => (hx u).1 i,?_,?_⟩
    · intro u
      simpa only [hb] using (show (∑ i, count (d i) (f i) (x+(u:Plane))) = 1 from (hx u).2.1)
    · intro i j
      funext u
      rw [hb j,hb i,restrict_count,restrict_count,e,e]
      exact (hx u).2.2 i j
  have he := (progression_step bc k).cover 0
  simpa only [F,restrict_count,AddSubgroup.coe_nsmul,AddSubgroup.coe_zero,add_zero,b] using he

end Dilate
end PlanarTiling
