import PlanarTiling.PencilLayer

/-! A section of the map onto the next quotient propagates all
pencil relations. The calculation uses commutation only. -/
noncomputable section
namespace PlanarTiling.Pencil
open Function Module
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
variable {X Y : Module.End ℂ V} {M : Submodule ℂ V} {L : E →ₗ[ℂ] V}
variable {G : Type} [AddCommGroup G] [Module ℂ G] {s : G →ₗ[ℂ] E}

def nextMap (Y : Module.End ℂ V) (L : E →ₗ[ℂ] V) (s : G →ₗ[ℂ] E) := Y ∘ₗ L ∘ₗ s

theorem mem_of_sub {A : Submodule ℂ V} {x y : V} (h : x - y ∈ A) (hy : y ∈ A) :
    x ∈ A := by simpa only [sub_add_cancel] using A.add_mem h hy

theorem Layer.advance (h : Layer X Y M L) (hc : Commute X Y)
    (hs : ∀ u, ∃ v, Y (L u) - Y (L (s v)) ∈ extend M L) :
    Layer X Y (extend M L) (nextMap Y L s) := by
  let A := extend M L
  let B := extend A (nextMap Y L s)
  have hab : A ≤ B := base_le _ _
  have hy (u : E) : Y (L u) ∈ B := by
    obtain ⟨v,hv⟩ := hs u
    exact mem_of_sub (hab hv) (image_mem A (nextMap Y L s) v)
  have hx (u : E) : X (L u) ∈ B := by
    obtain ⟨v,hv⟩ := h.replaceX u
    exact mem_of_sub (hab hv) (hy v)
  have hY (a : V) (ha : a ∈ A) : Y a ∈ B := by
    obtain ⟨b,hb,c,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add]
    exact B.add_mem (hab (h.right b hb)) (hy u)
  have hX (a : V) (ha : a ∈ A) : X a ∈ B := by
    obtain ⟨b,hb,c,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add]
    exact B.add_mem (hab (h.left b hb)) (hx u)
  have eq (a : V) : X (Y a) = Y (X a) := LinearMap.congr_fun hc.eq a
  refine ⟨hX,hY,?_,?_⟩
  · intro u
    obtain ⟨v,hv⟩ := h.replaceX (s u)
    obtain ⟨w,hw⟩ := hs v
    have he := B.add_mem (hY _ hv) (hY _ hw)
    rw [map_sub,map_sub,sub_add_sub_cancel,← eq] at he
    exact ⟨w,he⟩
  intro z u
  obtain ⟨v,hv⟩ := h.replaceY z (s u)
  obtain ⟨w,hw⟩ := hs v
  have he := B.add_mem (hY _ hv) (B.sub_mem (hX _ hw) (B.smul_mem z (hY _ hw)))
  refine ⟨w,?_⟩
  rw [map_sub,map_sub,map_smul,map_sub,map_sub,← eq] at he
  change Y (Y (L (s u))) - (X (Y (L (s w))) - z • Y (Y (L (s w)))) ∈ B
  convert he using 1
  rw [smul_sub]
  abel

end PlanarTiling.Pencil
