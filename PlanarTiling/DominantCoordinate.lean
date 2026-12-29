import PlanarTiling.AllOrders

/-! A finite family of controlled vector sequences has a scalar
coordinate which dominates all coordinates along the ultrafilter. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ : SeqR} {a b c : SeqC}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {x y : ℕ → V} {p q : SeqR}
variable {I : Type} {S : Finset I} {u : I → ℕ → V} {θ : SeqR}

theorem total_order {E F : Type} [Norm E] [Norm F] (e : ℕ → E) (f : ℕ → F) :
    e =O[L] f ∨ f =O[L] e := by
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun n =>
    le_total ‖e n‖ ‖f n‖ : ∀ᶠ n in L, _) with h | h
  · exact Or.inl (IsBigO.of_bound 1 (by simpa only [one_mul] using h))
  exact Or.inr (IsBigO.of_bound 1 (by simpa only [one_mul] using h))

theorem finite_winner (s : Finset I) (hs : s.Nonempty) (r : I → I → Prop)
    (ht : ∀ i j k, r i j → r j k → r i k) (hc : ∀ i j, r i j ∨ r j i) :
    ∃ i ∈ s, ∀ j ∈ s, r i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have h₀ (j : I) : r j j := (hc j j).elim id id
    by_cases hn : s.Nonempty
    · obtain ⟨j,hj,h⟩ := ih hn
      rcases hc i j with he|he
      · exact ⟨i,Finset.mem_insert_self _ _,fun k hk =>
          (Finset.mem_insert.mp hk).elim (fun h => h.symm ▸ h₀ i) (fun hh => ht _ _ _ he (h k hh))⟩
      exact ⟨j,Finset.mem_insert_of_mem hj,fun k hk =>
        (Finset.mem_insert.mp hk).elim (fun h => h.symm ▸ he) (h k)⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp [h₀]

theorem maximal_scalar (hx : Ctrl 1 x) :
    ∃ f : V →ₗ[ℂ] ℂ, Ctrl (fun n => ‖f (x n)‖) x := by
  obtain ⟨E,hE,he⟩ := hx.range
  by_cases h : Nontrivial E
  · let b := Module.finBasis ℂ E
    let v : ℕ → E := fun n => ⟨x n,he n⟩
    let t := fun i n => b.coord i (v n)
    have hp : 0 < finrank ℂ E := Module.finrank_pos (M := E) (R := ℂ)
    haveI : Nonempty (Fin (finrank ℂ E)) := ⟨⟨0,hp⟩⟩
    obtain ⟨i,_,hi⟩ := finite_winner Finset.univ Finset.univ_nonempty
      (fun i j => t j =O[L] t i) (fun _ _ _ h g => g.trans h)
      (fun i j => total_order (t j) (t i))
    obtain ⟨f,hf⟩ := (b.coord i).exists_extend
    have hctrl := sumCtrl (p := fun n => ‖t i n‖)
      (u := fun k n => b.repr (v n) k • b k) Finset.univ
      (fun k hk => single _ (hi k hk).norm_right)
    simp only [b.sum_repr] at hctrl
    have eq (n : ℕ) : f (x n) = t i n := LinearMap.congr_fun hf (v n)
    refine ⟨f,?_⟩
    simp_rw [eq]
    exact hctrl.map E.subtype
  haveI := not_nontrivial_iff_subsingleton.mp h
  have eq : x = fun _ => 0 := funext fun n =>
    congrArg Subtype.val (Subsingleton.elim (⟨x n,he n⟩ : E) 0)
  rw [eq]
  exact ⟨0,null _ _⟩

theorem dominant_scalar (hs : S.Nonempty) (hu : ∀ i ∈ S, Ctrl 1 (u i)) :
    ∃ i ∈ S, ∃ f : V →ₗ[ℂ] ℂ, ∀ j ∈ S, Ctrl (fun n => ‖f (u i n)‖) (u j) := by
  choose! f hf using fun i hi => maximal_scalar (hu i hi)
  let t := fun i n => f i (u i n)
  obtain ⟨i,hi,h⟩ := finite_winner S hs (fun i j => t j =O[L] t i)
    (fun _ _ _ h g => g.trans h) (fun i j => total_order (t j) (t i))
  exact ⟨i,hi,f i,fun j hj => (hf j hj).trans (h j hj).norm_left.norm_right⟩

end PlanarTiling.Flat
