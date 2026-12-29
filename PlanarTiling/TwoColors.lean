import PlanarTiling.IsolatedJump

/-! Central symmetry of a unit-vector-valued partition leaves at
most two colours. The centres of the windows are arbitrary. -/
noncomputable section
namespace PlanarTiling.Ray
open Set Function Filter MeasureTheory Topology Shift
variable {I K : Type*} {p : Plane} {s : Finset I} {u : I → Plane} {F : K → Config}

def TwoColors (p : Plane) (F : K → Config) : Prop :=
  ∃ i j, NearAE volume p (fun x => ColorAt (fun k => F k x) i ∨ ColorAt (fun k => F k x) j)

theorem two_of_mirror (hp : NearAE volume p (fun x => Pure (fun k => F k x)))
    {c : K → ℤ} (h : NearAE volume p (fun x => ∀ k, F k x + F k (mirror p x) = c k)) :
    TwoColors p F := by
  let v := fun x k => F k x
  have he : NearAE volume p (fun x =>
      Pure (v x) ∧ Pure (v (mirror p x)) ∧ v x + v (mirror p x) = c) := by
    rw [nearAE_iff]
    filter_upwards [nearAE_iff.mp hp,(mirror_lim p).eventually (nearAE_iff.mp hp),
      nearAE_iff.mp h] with x hx hy hz
    exact ⟨hx,hy,funext hz⟩
  obtain ⟨x,hx,hy,hz⟩ := he.exists
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  refine ⟨i,j,he.mono ?_⟩
  rintro y ⟨ha,hb,hc⟩
  change ColorAt (v y) i ∨ ColorAt (v y) j
  rcases pure_pair ha hb ⟨i,hi⟩ ⟨j,hj⟩ (hc.trans hz.symm) with e|e
  · exact Or.inl ((show v y = _ from e).symm ▸ hi)
  · exact Or.inr ((show v y = _ from e).symm ▸ hj)

variable [Fintype K] (C : Chart p s u F)

theorem Chart.isolated (h : ∀ i ∈ s, ∀ k, ¬ Accumulates (C.Z k i)) : TwoColors p F := by
  classical
  choose! B hB using fun i hi k => reflection_sum (h i hi k)
  apply two_of_mirror (C.valid.mono (fun _ hx => hx.1))
    (c := fun k => C.c k+C.c k+∑ i ∈ s, B i k)
  have he : ∀ᶠ x in 𝓝 p ⊓ ae volume, ∀ i ∈ s, ∀ k,
      C.Z k i (det (u i) (x-p)) + C.Z k i (-det (u i) (x-p)) = B i k :=
    s.eventually_all.mpr fun i hi => eventually_all.mpr fun k =>
      (transverse_near (C.nz i) p).eventually (nearAE_iff.mp (hB i hi k))
  rw [nearAE_iff]
  filter_upwards [nearAE_iff.mp C.valid,(mirror_lim p).eventually (nearAE_iff.mp C.valid),he]
    with x hx hy hz k
  rw [hx.2 k,hy.2 k,add_add_add_comm,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mirror_det,hz i hi k]

theorem Chart.split (C : Chart p s u F) :
    (∃ d : Plane, d ≠ 0 ∧ AlongRay p d F) ∨ TwoColors p F := by
  classical
  by_cases h : ∃ i ∈ s, ∃ k, Accumulates (C.Z k i)
  · obtain ⟨i,hi,k,hk⟩ := h
    exact Or.inl ⟨u i,C.nz i,C.dominant hi hk⟩
  · push_neg at h
    exact Or.inr (C.isolated h)

end PlanarTiling.Ray
