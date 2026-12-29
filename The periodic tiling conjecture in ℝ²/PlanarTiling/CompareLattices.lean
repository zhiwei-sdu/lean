import PlanarTiling.Independent
import PlanarTiling.Quotient

/-! Two finite coset covers of a set with infinite transverse projection
force an integer relation between the two second generators. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Corner
variable {S T : Region} {u v w x y : Plane}

theorem lat_first (u v : Plane) : u ∈ lattice u v := ⟨1,0,by simp⟩

theorem lat_second (u v : Plane) : v ∈ lattice u v := ⟨0,1,by simp⟩

theorem lat_mono (hx : x ∈ lattice u v) (hy : y ∈ lattice u v) :
    lattice x y ⊆ lattice u v := by
  rintro _ ⟨a,b,rfl⟩
  exact (spanL u v).add_mem ((spanL u v).zsmul_mem hx a) ((spanL u v).zsmul_mem hy b)

theorem CosetCover.mono (h : CosetCover S u v) (ht : T ⊆ S) : CosetCover T u v := by
  obtain ⟨A,ha,hA⟩ := h
  exact ⟨A,ha,fun a h => hA a (ht h)⟩

theorem CosetCover.enlarge (h : CosetCover S x y) (hx : x ∈ lattice u v)
    (hy : y ∈ lattice u v) : CosetCover S u v := by
  obtain ⟨A,ha,hA⟩ := h
  refine ⟨A,ha,fun a h => ?_⟩
  obtain ⟨b,hb,e⟩ := hA a h
  exact ⟨b,hb,lat_mono hx hy e⟩

theorem transverse_collision (h : (det u '' S).Infinite)
    (hv : CosetCover S u v) (hw : CosetCover S u w) :
    ∃ x y, det u x ≠ det u y ∧ x-y ∈ lattice u v ∧ x-y ∈ lattice u w := by
  classical
  obtain ⟨A,ha,hA⟩ := hv
  obtain ⟨B,hb,hB⟩ := hw
  have he : ∀ r ∈ det u '' S, ∃ x a b, det u x = r ∧ (a,b) ∈ A ×ˢ B ∧
      x-a ∈ lattice u v ∧ x-b ∈ lattice u w := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,h1,h2⟩ := hA x hx
    obtain ⟨b,h3,h4⟩ := hB x hx
    exact ⟨x,a,b,rfl,⟨h1,h3⟩,h2,h4⟩
  choose! p a b hp hab hav hbw using he
  have hm : MapsTo (fun r => (a r,b r)) (det u '' S) (A ×ˢ B) := hab
  obtain ⟨r,hr,t,ht,hne,eq⟩ := h.exists_ne_map_eq_of_mapsTo hm (ha.prod hb)
  obtain ⟨ea,eb⟩ := Prod.mk.inj eq
  refine ⟨p r,p t,by rwa [hp r hr,hp t ht],?_,?_⟩
  · simpa only [ea,sub_sub_sub_cancel_right] using (spanL u v).sub_mem (hav r hr) (hav t ht)
  · simpa only [eb,sub_sub_sub_cancel_right] using (spanL u w).sub_mem (hbw r hr) (hbw t ht)

theorem compare_covers (h : (det u '' S).Infinite)
    (hv : CosetCover S u v) (hw : CosetCover S u w) :
    ∃ k : ℤ, k ≠ 0 ∧ k • w ∈ lattice u v := by
  obtain ⟨p,q,hne,h1,a,b,e⟩ := transverse_collision h hv hw
  refine ⟨b,?_,?_⟩
  · intro hb
    rw [hb,zero_smul,add_zero] at e
    apply hne
    rw [sub_eq_iff_eq_add.mp e,← Int.cast_smul_eq_zsmul ℝ]
    simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  · have hu := (spanL u v).zsmul_mem (lat_first u v) a
    rw [e] at h1
    simpa only [add_sub_cancel_left] using (spanL u v).sub_mem h1 hu

end PlanarTiling.Shift
