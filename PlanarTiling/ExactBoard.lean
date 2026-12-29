import PlanarTiling.BoardPeriod

/-! Make an almost-everywhere equation pointwise by removing a
common invariant null set from both tile and target. Every subsequent
solution carried by the same site set transfers back to the original
almost-everywhere problem. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Filter MeasureTheory Shift
variable {Ω E X : Region} {B G : Config} {L : AddSubgroup Plane}

open Classical in
theorem restrict_tile (hs : support B ⊆ E) (hp : ∀ a ∈ E, Period X a) (x : Plane) :
    conv (lamp (Ω ∩ X)) B x = if x ∈ X then conv (lamp Ω) B x else 0 := by
  classical
  split
  · rename_i hx
    apply finsum_congr
    intro a
    by_cases ha : B a = 0
    · simp only [ha,zero_mul]
    have he := hp a (hs ha) (x-a)
    rw [sub_add_cancel] at he
    simp only [lamp,mem_inter_iff,he.mpr hx,and_true]
  · rename_i hx
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    by_cases ha : B a = 0
    · simp only [ha,zero_mul]
    have he := hp a (hs ha) (x-a)
    rw [sub_add_cancel] at he
    have hh : x-a ∉ Ω ∩ X := fun h => hx (he.mp h.2)
    rw [lamp_off hh,mul_zero]

theorem good_set (hc : E.Countable) (h : Solves Ω B G) :
    ∃ X : Region, (∀ᵐ x ∂volume, x ∈ X) ∧ (∀ a ∈ E, Period X a) ∧
      ∀ x ∈ X, conv (lamp Ω) B x = G x := by
  let H := AddSubgroup.closure (range (fun a : ↥E => a.val))
  letI : Countable ↥E := hc.to_subtype
  letI : Countable H := countable_generated _
  let X := {x : Plane | ∀ g : H, conv (lamp Ω) B (x+(g:Plane)) = G (x+(g:Plane))}
  refine ⟨X,ae_orbit H h,?_,fun x hx => ?_⟩
  · intro a ha
    have he : a ∈ H := AddSubgroup.subset_closure ⟨⟨a,ha⟩,rfl⟩
    intro x
    constructor
    · intro hx g
      simpa only [add_assoc] using hx (⟨a,he⟩+g)
    · intro hx g
      simpa only [AddSubgroup.coe_sub,add_assoc,add_sub_cancel] using hx (g-⟨a,he⟩)
  · simpa using hx (0:H)

theorem extend_site_period (hn : E.Nonempty) (h : ∀ a ∈ E, Period X a)
    {v : Plane} (hv : Period E v) : Period X v := by
  obtain ⟨x,hx⟩ := hn
  simpa only [neg_add_cancel_left] using (h x hx).neg.add (h (x+v) ((hv x).mp hx))

theorem exact_board (ha : Admissible Ω) (hn : E.Nonempty) (hl : LocFinite E)
    (hs : support B ⊆ E) (hc : Solves Ω B G) (hb : Binary G) (ht : TargetPeriods L G) :
    ∃ C : Board, C.E = E ∧ conv (lamp C.Ω) B = C.G ∧
      (∀ u ∈ L, Period E u → u ∈ C.allowed) ∧
      ∀ A, support A ⊆ E → conv (lamp C.Ω) A = C.G → Solves Ω A G := by
  classical
  obtain ⟨X,hX,hp,he⟩ := good_set hl.countable hc
  have hx : (Ω ∩ X).Nonempty := by
    by_contra hh
    apply ha.2.2.ne'
    exact measure_mono_null (fun x hy hx => hh ⟨x,hy,hx⟩) (ae_iff.mp hX)
  let g : Config := fun x => if x ∈ X then G x else 0
  have hg : Binary g := by
    intro x
    unfold g
    split
    · exact hb _
    · exact Or.inl rfl
  let C : Board := ⟨E,Ω ∩ X,g,hl,ha.1.subset inter_subset_left,hx,hg⟩
  refine ⟨C,rfl,?_,?_,?_⟩
  · funext x
    change conv (lamp (Ω ∩ X)) B x = g x
    rw [restrict_tile hs hp]
    unfold g
    split
    · exact he _ ‹_›
    · rfl
  · intro u hu h
    refine ⟨h,fun x => ?_⟩
    change g (x+u) = g x
    unfold g
    rw [← extend_site_period hn hp h x,ht u hu x]
  intro A hA h
  filter_upwards [hX] with x hh
  have hv : conv (lamp (Ω ∩ X)) A x = g x := congrFun h x
  unfold g at hv
  rwa [restrict_tile hA hp,if_pos hh,if_pos hh] at hv

end PlanarTiling.Average
