import PlanarTiling.ClearSteps

/-! Localizing to the lattice coset of a single occupied site.
A maximal nonvanishing subproduct there furnishes a whole line of sites
in the common FLC set. This step allows cancellation in every factor. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Corner
variable {u w x y d : Plane} {v : Plane → Plane} {s : Finset Plane} {f : Config}

theorem progression_in_coset (hd : d ∈ lattice u w) (hy : x-y ∈ lattice u w)
    (he : ∀ z, x-z ∈ lattice u w → f z = f (z+d)) (n : ℤ) :
    f (y+n • d) = f y := by
  have hm (k : ℤ) : x-(y+k • d) ∈ lattice u w := by
    rw [sub_add_eq_sub_sub]
    exact (spanL u w).sub_mem hy ((spanL u w).zsmul_mem hd k)
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_zsmul,one_zsmul,← add_assoc,← he _ (hm _)]
    exact ih
  | pred m ih =>
    rw [he _ (hm _),sub_zsmul,one_zsmul,add_assoc,neg_add_cancel_right]
    exact ih

theorem occupied_line (h : piece f s v = 0) (hv : ∀ i ∈ s, v i ∈ lattice u w)
    (hx : x ∈ support f) :
    ∃ i ∈ s, ∃ y ∈ linesAt (pool f s v) (v i), x-y ∈ lattice u w := by
  classical
  let Q (t : Finset Plane) := ∃ z, x-z ∈ lattice u w ∧ piece f t v z ≠ 0
  let T := s.powerset.filter Q
  have h0 : T.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      x,?_,by rwa [piece_empty]⟩⟩
    rw [sub_self]
    exact (spanL u w).zero_mem
  obtain ⟨t,ht,hmax⟩ := T.exists_max_image Finset.card h0
  obtain ⟨ht',y,hy,hn⟩ := Finset.mem_filter.mp ht
  have hts := Finset.mem_powerset.mp ht'
  have hex : ∃ i ∈ s, i ∉ t := by
    by_contra! hh
    have ht0 := Finset.Subset.antisymm hts hh
    rw [ht0,h] at hn
    exact hn rfl
  obtain ⟨i,hi,hit⟩ := hex
  have he (z : Plane) (hz : x-z ∈ lattice u w) : piece f t v z = piece f t v (z+v i) := by
    by_contra hne
    have hp : insert i t ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hts),z,hz,?_⟩
      rw [piece_insert f v hit,delta_apply]
      exact sub_ne_zero.mpr hne
    have hlt := hmax _ hp
    rw [Finset.card_insert_of_notMem hit] at hlt
    omega
  refine ⟨i,hi,y,?_,hy⟩
  rintro _ ⟨k,rfl⟩
  exact ⟨t,hts,by rwa [progression_in_coset (hv _ hi) hy he k]⟩

theorem collect_cosets (h : piece f s v = 0) (hv : ∀ i ∈ s, v i ∈ lattice u w)
    (hc : ∀ i ∈ s, CosetCover (linesAt (pool f s v) (v i)) u w) :
    CosetCover (support f) u w := by
  classical
  unfold CosetCover at hc
  choose! A ha hb using hc
  refine ⟨_,s.finite_toSet.biUnion ha,?_⟩
  intro x hx
  obtain ⟨i,hi,y,hy,hxy⟩ := occupied_line h hv hx
  obtain ⟨z,hz,hyz⟩ := hb i hi y hy
  refine ⟨z,mem_biUnion hi hz,?_⟩
  simpa only [sub_add_sub_cancel] using (spanL u w).add_mem hxy hyz

end PlanarTiling.Shift
