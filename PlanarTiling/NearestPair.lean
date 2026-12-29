import PlanarTiling.ClusterScale

/-! An actual minimum distance is attained by a fixed pair along
the ultrafilter. In a single cluster one length also bounds its diameter. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ θ : SeqR} {I : Type} {S : Finset I} {x : I → ℕ → Plane}
    {i j k : I} {v w : ℕ → Plane}

theorem Positions.closest (h : Positions S x) (hs : Many S) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Spacing (mag (x i - x j)) S x := by
  classical
  have hn : S.offDiag.Nonempty := by
    obtain ⟨a,ha,b,hb,h⟩ := hs
    exact ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,h⟩⟩
  let d := fun p : I × I => x p.1 - x p.2
  obtain ⟨⟨i,j⟩,hp,hw⟩ := finite_winner _ hn (fun p q => d p =O[L] d q)
    (fun _ _ _ e f => e.trans f) (fun _ _ => total_order _ _)
  obtain ⟨hi,hj,he⟩ := Finset.mem_offDiag.mp hp
  refine ⟨i,hi,j,hj,he,h.length hi hj he,fun a ha b hb h' =>
    (hw (a,b) (Finset.mem_offDiag.mpr ⟨ha,hb,h'⟩)).norm_left,?_⟩
  exact fun _ => ⟨i,hi,j,hj,he,1,one_pos,by rw [pow_one]; exact isBigO_refl _ _⟩

def OneCluster (δ : SeqR) (S : Finset I) (x : I → ℕ → Plane) :=
  ∀ i ∈ S, ∀ j ∈ S, Close δ (x i - x j)

theorem Spacing.cluster {T : Finset I} (h : Spacing δ S x) (ht : T ⊆ S)
    (hc : OneCluster δ T x) : Spacing δ T x := by
  refine ⟨h.scale,fun i hi j hj => h.lower i (ht hi) j (ht hj),?_⟩
  rintro ⟨i,hi,j,hj,he⟩
  exact ⟨i,hi,j,hj,he,hc i hi j hj⟩

theorem Positions.cover (h : Positions S x) (hs : Spacing δ S x)
    (hc : OneCluster δ S x) (hi : i ∈ S) :
    ∃ θ : SeqR, Scale θ ∧ (∃ k : ℕ, 0 < k ∧ (θ^k) =O[L] δ) ∧
      ∀ j ∈ S, (x j - x i) =O[L] θ := by
  let d := fun j => x j - x i
  obtain ⟨j,hj,hw⟩ := finite_winner S ⟨i,hi⟩ (fun p q => d q =O[L] d p)
    (fun _ _ _ e f => f.trans e) (fun _ _ => total_order _ _)
  by_cases he : j = i
  · subst j
    refine ⟨δ,hs.scale,⟨1,one_pos,by rw [pow_one]; exact isBigO_refl _ _⟩,fun k hk =>
      (hw _ hk).trans ?_⟩
    simp only [d,sub_self]
    exact isBigO_zero _ _
  exact ⟨mag (d j),h.length hj hi he,hc j hj i hi,fun k hk => (hw k hk).norm_right⟩

theorem Spacing.apart (h : Spacing δ S x) {m : ℕ} (hm : 0 < m)
    (ho : (θ^m) =O[L] δ) (a : I) : Apart θ S (fun i => x i - x a) := by
  intro i hi j hj he
  refine ⟨m,hm,?_⟩
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
  exact ho.trans (h.lower i hi j hj he)

end PlanarTiling.Flat
