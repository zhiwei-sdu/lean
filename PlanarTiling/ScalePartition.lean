import PlanarTiling.NearestPair

/-! For more than one cluster, both the representatives and each
fiber have strictly fewer indices. Tightness is used for the first drop. -/
noncomputable section
namespace PlanarTiling.Flat
open Function Module Asymptotics Filter Topology
variable {δ θ : SeqR} {I : Type} {S : Finset I} {x : I → ℕ → Plane}
    {i j k : I} {v w : ℕ → Plane}

structure Clustering (δ : SeqR) (S : Finset I) (x : I → ℕ → Plane) (g : I → I) : Prop where
  mem : ∀ i ∈ S, g i ∈ S
  close : ∀ i ∈ S, Close δ (x i - x (g i))
  equal : ∀ i ∈ S, ∀ j ∈ S, Close δ (x i - x j) → g i = g j

theorem clustering (δ : SeqR) (x : I → ℕ → Plane) (hs : S.Nonempty) :
    ∃ g, Clustering δ S x g := by
  haveI : Nonempty I := ⟨hs.choose⟩
  let P := fun i j => j ∈ S ∧ Close δ (x i - x j)
  let g := fun i => Classical.epsilon (P i)
  have h (i : I) (hi : i ∈ S) : P i (g i) :=
    Classical.epsilon_spec ⟨i,hi,by rw [sub_self]; exact close_zero _⟩
  refine ⟨g,fun i hi => (h i hi).1,fun i hi => (h i hi).2,?_⟩
  intro i _ j _ hc
  apply congrArg Classical.epsilon
  funext k
  exact propext (and_congr_right fun _ => ⟨hc.swap.chain,hc.chain⟩)

variable [DecidableEq I] {g : I → I}

def fiber (S : Finset I) (g : I → I) (i : I) := S.filter fun j => g j = i

theorem fiber_subset (S : Finset I) (g : I → I) (i : I) : fiber S g i ⊆ S :=
  Finset.filter_subset _ _

theorem Clustering.same (hg : Clustering δ S x g) (i : I) :
    OneCluster δ (fiber S g i) x := by
  intro j hj k hk
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
  have h := hg.close _ hj
  rw [hj',← hk'] at h
  exact h.chain (hg.close _ hk).swap

theorem Clustering.fewer (hg : Clustering δ S x g) (hs : Spacing δ S x)
    (hc : ¬OneCluster δ S x) : (S.image g).card < S.card := by
  have hm : Many S := by
    by_contra hn
    apply hc
    intro i hi j hj
    have he : i = j := by_contra fun h => hn ⟨i,hi,j,hj,h⟩
    rw [he,sub_self]
    exact close_zero _
  obtain ⟨i,hi,j,hj,hne,h⟩ := hs.tight hm
  exact lt_of_le_of_ne Finset.card_image_le fun h' =>
    hne (Finset.card_image_iff.mp h' hi hj (hg.equal _ hi _ hj h))

theorem Clustering.smaller (hg : Clustering δ S x g) (hc : ¬OneCluster δ S x)
    (i : I) : (fiber S g i).card < S.card := by
  apply Finset.card_lt_card
  refine ⟨fiber_subset _ _ _,fun h => hc ?_⟩
  exact fun j hj k hk => hg.same i j (h hj) k (h hk)

theorem Clustering.many (hg : Clustering δ S x g) (hc : ¬OneCluster δ S x) :
    Many (S.image g) := by
  by_contra h
  apply hc
  intro i hi j hj
  have e : g i = g j := by_contra fun he =>
    h ⟨_,Finset.mem_image_of_mem _ hi,_,Finset.mem_image_of_mem _ hj,he⟩
  have h' := hg.close _ hi
  rw [e] at h'
  exact h'.chain (hg.close _ hj).swap

theorem Clustering.transverse (hg : Clustering δ S x g) (hs : Spacing δ S x)
    (hc : ¬OneCluster δ S x) (hp : Positions S x) :
    ∃ θ : SeqR, Spacing θ (S.image g) x ∧ ∀ k : ℕ, δ =O[L] (θ^k) := by
  have hr := hp.restrict (Finset.image_subset_iff.mpr hg.mem)
  obtain ⟨i,hi,j,hj,hne,h⟩ := hr.closest (hg.many hc)
  refine ⟨_,h,remote hs.scale ?_⟩
  intro he
  obtain ⟨i,hai,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j,haj,rfl⟩ := Finset.mem_image.mp hj
  exact hne (hg.equal i hai j haj (((hg.close _ hai).chain he).chain (hg.close _ haj).swap))

end PlanarTiling.Flat
