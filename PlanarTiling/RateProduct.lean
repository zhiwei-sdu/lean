import PlanarTiling.ColumnProduct

/-! The final signed configuration has a finite alphabet of column
densities. Retracing all nonvertical differences gives the product
equation for the positive weights of the projected cover. -/
noncomputable section
namespace PlanarTiling.LineMass
open Set Function Filter Topology MeasureTheory Metric Average
open scoped Pointwise
variable {w v : ℝ → ℝ} {a b c t R C x y z : ℝ}
open Project Shift
variable {A Ω : Region} {F H : Weight} {M : Config} {p : Plane} {S : Set ℝ}
variable {s : Finset Plane} {d : Plane → Plane} {g : ℝ → ℝ} {J : Finset ℝ}
open LinearWindow

def RateLaw (M : Config) : Prop :=
  ∀ (g : ℝ → ℝ) (R c : ℝ), Kernel g R → Tame (rate (realOf M)) →
    Constant g (rate (realOf M)) c → Soluble (fun _ : Unit => rate (realOf M))

theorem rate_delta (h : Tame (realOf M)) (p : Plane) :
    rate (realOf (act (delta p) M)) = jump p.1 (rate (realOf M)) := by
  funext x
  have he : row (realOf (act (delta p) M)) x = row (realOf M) x -
      (fun y => row (realOf M) (x+p.1) (y+p.2)) := by
    rw [real_delta]
    rfl
  rw [rate,he,density_sub (h.row x) ((h.row _).shift _),(h.row _).density_shift]
  rfl

theorem terminal_law (ht : Tame (realOf M)) (hl : LocalImages horizontal (support M))
    (hs : Soluble (row (realOf M))) : RateLaw M := by
  intro g R c hR hw he
  have hi : ∀ x, IntegralWeights (row (realOf M) x) := fun x y => ⟨M (x,y),rfl⟩
  have hb : ∀ R, ∃ C, ∀ a, Bound (row (realOf M) a) R C := by
    intro R
    obtain ⟨C,hC⟩ := ht.2 R
    exact ⟨C,hC.row⟩
  have hf : (range (rate (realOf M))).Finite := finite_densities ht.row hi hb hs
  obtain ⟨t,hp,hper⟩ := finite_alphabet_period hR (finite_rate_support hl hs) hf he
  exact soluble_positive (fun _ => hw) hp (soluble_zero (fun _ => jump_period.mpr hper))

theorem RateLaw.remove (h : RateLaw (act (delta p) M)) (hp : p.1 ≠ 0)
    (ht : Tame (realOf M)) : RateLaw M := by
  intro g R c hR hw he
  unfold RateLaw at h
  rw [rate_delta ht] at h
  apply soluble_step (fun _ => hw) hp
  exact h g R (c-c) hR (hw.jump _) (he.sub (he.shift _) hR.bdd hw.1 (hw.shift _).1)

theorem RateLaw.remove_piece (h : RateLaw (Shift.piece M s d))
    (hd : ∀ i ∈ s, (d i).1 ≠ 0) (ht : Tame (realOf M)) : RateLaw M := by
  induction s using Finset.induction_on with
  | empty => rwa [piece_empty] at h
  | @insert i s hi ih =>
    rw [piece_insert M d hi] at h
    exact ih (h.remove (hd i (Finset.mem_insert_self _ _)) (tame_piece ht _ _))
      (fun j hj => hd j (Finset.mem_insert_of_mem hj))

theorem initial_rate (ha : Admissible Ω) (hc : Covers Ω A) (hp : InitialProduct A) :
    RateLaw (lamp A) := by
  obtain ⟨s,v,hs,hl,he⟩ := hp
  have ht := tame_cover ha hc
  have hu := tame_piece ht s v
  obtain ⟨T,d,hd,hk⟩ := split_product hu he
  exact ((terminal_law (tame_piece hu T d) (piece_images hl _ _) hk).remove_piece hd hu).remove_piece
    hs ht

theorem projection_expansion (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hc : Covers Ω A) (hr : Recurrent A) (hp : InitialProduct A) :
    ∃ J u, Reduced J ∧ Expansion J (rate (realOf (lamp A))) u := by
  obtain ⟨R,hR⟩ := footprint_kernel ha hm
  have ht := tame_rate ha hc hr
  obtain ⟨J,hJ,hk⟩ := initial_rate ha hc hp _ _ _ hR ht (rate_equation ha hm hc hr)
  obtain ⟨u,hu⟩ := decomposition hJ ht (hk ())
  exact ⟨J,u,hJ,hu⟩

end PlanarTiling.LineMass
