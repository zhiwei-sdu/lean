import PlanarTiling.SmallSteps

/-! Finitely many offsets tending to zero suffice to localize the
matrix identity. The conclusion holds almost everywhere on the
smaller ball for every sufficiently late member of the family. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Filter Topology Function MeasureTheory Metric Equiv
variable {X G I : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} {l : Filter X} {p : G} {r R : ℝ}

theorem small_local (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hr : r < R) {P : X → G → Prop}
    (h : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ ball p R → P n x)
    {u : X → G} (hu : Tendsto u l (𝓝 0)) :
    ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ ball p r → P n (x + u n) := by
  filter_upwards [h,Metric.tendsto_nhds.mp hu (R-r) (sub_pos.mpr hr)] with n hn he
  filter_upwards [(tr (-u n)).quasiMeasurePreserving.ae hn] with x hx hxr
  rw [sub_neg_eq_add] at hx
  apply hx
  rw [mem_ball] at hxr ⊢
  have hz : dist (x+u n) x < R-r := by simpa [dist_eq_norm] using he
  linarith [dist_triangle (x+u n) x p]

variable [Fintype I] [DecidableEq I] {v : X → I → I → G} {u : X → G}
    {F : I → G → ℤ} {B : ℕ}

theorem small_system (tr : ∀ a : G, MeasurePreserving (fun x : G => x-a) μ μ)
    (hr : r < R) (hb : ∀ i x, (F i x).natAbs ≤ B)
    (hv : ∀ i j, Tendsto (fun n => v n i j) l (𝓝 0))
    (hu : Tendsto u l (𝓝 0)) (c : X → I → ℤ)
    (h : ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ ball p R → ∀ i, ∑ j, F j (x+v n i j) = c n i)
    (k : I) :
    ∀ᶠ n in l, ∀ᵐ x ∂μ, x ∈ ball p r →
      act (differences Finset.univ (permStep B (v n) (u n))) (F k) x = 0 := by
  classical
  let D := smallGroup l G
  let V : I → I → ↥D := fun i j => ⟨_,hv i j⟩
  let U : ↥D := ⟨u,hu⟩
  obtain ⟨s,hs⟩ := finite_tests V k U B
  let e := evalSmall l G
  have ht : ∀ᶠ n in l, ∀ z ∈ s, ∀ᵐ x ∂μ, x ∈ ball p r →
      ∀ i, ∑ j, F j (x+e n z+v n i j) = c n i :=
    s.eventually_all.mpr fun z _ => small_local tr hr h (evalSmall_limit l G z)
  filter_upwards [h,ht] with n hn hn'
  have he := s.eventually_all.mpr hn'
  filter_upwards [hn,he] with x hx hz hxr
  let Y : I → ↥D → ℤ := fun i z => F i (x+e n z)
  have hh : RowTest V Y s := by
    intro z hzs i
    simp only [Y,map_add,← add_assoc]
    exact (hz z hzs hxr i).trans (hx (ball_subset_ball hr.le hxr) i).symm
  have eq := hs Y (fun i _ => hb i _) hh
  unfold Y at eq
  rw [pull_differences,map_zero,add_zero] at eq
  simp only [map_permStep] at eq
  exact eq

end PlanarTiling.Shift
