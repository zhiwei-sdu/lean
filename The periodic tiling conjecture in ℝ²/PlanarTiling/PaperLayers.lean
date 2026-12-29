import PlanarTiling.ProjectionFLC
import PlanarTiling.PeriodicProjection

/-!
# Periodic decomposition, preparation

We keep the strip targets in the projection argument and periodize
the layers before extracting their disjoint union. The horizontal
step is enlarged simultaneously for the sets and for their targets.
-/
noncomputable section
namespace PlanarTiling.Paper
open Set MeasureTheory Filter Project Shift Strip
variable {E V : Region} {N : ℝ}

theorem layer_dense (L : Layer N) (hne : L.A.Nonempty) : DenseSites L.A := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball a).mp
    (domain_bdd (0,L.t) (N,L.s))
  refine ⟨max r 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x
  obtain ⟨y,hy,m,n,hx⟩ := domain_rep L.independent
    (Λ := univ) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (mem_univ x)
  refine ⟨_,((L.side.int_mul n) _).mp (((L.vert.int_mul m) _).mp ha),?_⟩
  rw [← hx,dist_add_right,dist_add_right]
  exact lt_of_lt_of_le (Metric.mem_ball.mp (hr hy.2)) (le_max_left _ _)

theorem valid_congr (L : Layer N) (he : V =ᶠ[ae volume] E) (h : L.Valid V) :
    L.Valid E := by
  letI := L.loc.countable.to_subtype
  have hs : ∀ᵐ x ∂volume, ∀ a : ↥L.A, x-a.val ∈ V ↔ x-a.val ∈ E := by
    apply ae_all_iff.mpr
    intro a
    filter_upwards [(plane_translate a.val).quasiMeasurePreserving.ae he] with x hx
    exact Iff.of_eq hx
  filter_upwards [hs,h] with x hx h'
  rw [← h',conv,conv]
  congr 1
  funext a
  by_cases ha : a ∈ L.A
  · have hmem : x-a ∈ V ↔ x-a ∈ E := hx ⟨a,ha⟩
    by_cases hv : x-a ∈ V
    · rw [lamp_on hv,lamp_on (hmem.mp hv)]
    rw [lamp_off hv,lamp_off (mt hmem.mpr hv)]
  rw [lamp_off ha,zero_mul,zero_mul]

theorem projected_layers (ha : Admissible V) (hm : MeasurableSet V)
    (h : GoodProjection V) :
    ∃ (N : ℝ) (I : Type) (_ : Fintype I) (L : I → Layer N), 0 < N ∧
      Partition (fun i => (L i).U) ∧ ∀ i,
        (L i).Valid V ∧ MeasurableSet (L i).U ∧ Repeats (L i).U N := by
  classical
  obtain ⟨A,t,hc,hl,hs,ht,hr⟩ := h
  have hf := finitely_many_long ha hl
  obtain ⟨n,hn,hp⟩ := common_components hr hf
  have hpos : 0 < (n:ℝ)*t := mul_pos (by positivity) ht
  have hrep := hr.nat n
  have hf' : (pieces V (Project.cols A)).Finite := hf.insert _
  let I := ↥(pieces V (Project.cols A))
  letI : Fintype I := hf'.fintype
  let U (i : I) := band V i.val
  have meas (i : I) : MeasurableSet (U i) := by
    have hct := hl.countable.mono (piece_block i.property).1
    letI := hct.to_subtype
    have e : U i = ⋃ b : ↥i.val, (fun x : ℝ => x-b.val) ⁻¹' foot V := by
      ext x
      simp only [U,band,mem_setOf_eq,mem_iUnion,mem_preimage,Subtype.exists,exists_prop]
    rw [e]
    exact MeasurableSet.iUnion fun b => (foot_meas hm).preimage (measurable_id.sub_const _)
  have per (i : I) : Repeats (U i) (n*t) := by
    apply band_period
    rcases i with ⟨T,hT⟩
    rcases hT with rfl | hT
    · exact lone_period hrep _
    exact hp T hT
  have sol (i : I) : Periodized V (U i) (n*t) := by
    have hu := per i
    rcases i with ⟨T,hT⟩
    rcases hT with rfl | hT
    · exact lone_layer ha hm hc hl hrep
    obtain ⟨R,hR,hD⟩ := dense_parts ha hm
    apply Source.periodize _ ha hpos
    exact ⟨hu,part A T,⟨R,hR,hD A hc T hT⟩,
      hs.component_flc ha hm hc hl hpos hrep hT (hp _ hT),
      residues_of_cols hl hpos hrep T,(large_block hT).solves hm hc⟩
  choose B loc eq v hv vert k hk s side using sol
  let p := ∏ i, k i
  have hprod : 0 < p := Finset.prod_pos fun i _ => hk i
  have hdiv (i) : k i ∣ p := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
  choose w hw using fun i => side_multiple (side i) (hdiv i)
  have hN : 0 < (p:ℝ)*(n*t) := mul_pos (by positivity) hpos
  exact ⟨_,I,hf'.fintype,fun i => ⟨B i,U i,v i,w i,hN,hv i,loc i,vert i,hw i⟩,
    hN,bands_partition ha hm hc,fun i => ⟨eq i,meas i,(per i).nat p⟩⟩

end PlanarTiling.Paper
