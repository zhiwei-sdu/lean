import PlanarTiling.SiteLimit

/-! A matching consists of tracks and an exhaustion property.
A compact test set may contain its boundary. Extra tracks
converging to boundary points need not stay in the test set. -/
noncomputable section
namespace PlanarTiling.Sites
open Set Function Metric Filter Topology MeasureTheory
variable {X : Type*} {l : Filter X} {u : Ultrafilter X} {B : X → Region}
    {A Ω : Region} {m : X → ↥A → Plane}

structure Tracks (l : Filter X) (A : Region) (B : X → Region)
    (m : X → ↥A → Plane) : Prop where
  mem : ∀ a, ∀ᶠ n in l, m n a ∈ B n
  near : ∀ a, Tendsto (fun n => m n a) l (𝓝 a.val)
  exhaust : ∀ W : Region, IsCompact W → ∀ᶠ n in l, ∀ b ∈ B n, b ∈ W →
    ∃ a : ↥A, a.val ∈ W ∧ m n a = b

theorem meet {f g : X → Plane} {p : Plane} (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n))
    (hf : ∀ᶠ n in l, f n ∈ B n) (hg : ∀ᶠ n in l, g n ∈ B n)
    (hp : Tendsto f l (𝓝 p)) (hq : Tendsto g l (𝓝 p)) : f =ᶠ[l] g := by
  obtain ⟨δ,hδ,hd⟩ := uniform_gap ha
  have he := hp.dist hq
  rw [dist_self] at he
  filter_upwards [he.eventually (gt_mem_nhds hδ),hc,hf,hg] with n hn he' h₁ h₂
  exact by_contra fun hne => (hd _ he' _ h₁ _ h₂ hne).not_gt hn

theorem limit_tracks (ha : Admissible Ω)
    (hc : ∀ᶠ n in (u : Filter X), Covers Ω (B n)) :
    ∃ m, Tracks (u : Filter X) (limit (u : Filter X) B) B m := by
  classical
  let A := limit (u : Filter X) B
  choose f hm hn using fun a : ↥A => show ∃ g : X → Plane,
    (∀ᶠ n in (u : Filter X), g n ∈ B n) ∧ Tendsto g (u : Filter X) (𝓝 a.val) from a.property
  refine ⟨fun n a => f a n,hm,hn,?_⟩
  intro W hW
  by_contra he
  have h := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he)
  push_neg at h
  obtain ⟨S,hS,hs⟩ := eventually_iff_exists_mem.mp h
  choose! b hb hb' hb'' using hs
  have ht : ∀ᶠ n in (u : Filter X), n ∈ S := hS
  have hmem := ht.mono hb
  obtain ⟨p,hp,hb₁⟩ := compact_limit hW u b (ht.mono hb')
  let a : ↥A := ⟨p,b,hmem,hb₁⟩
  obtain ⟨n,hn',he'⟩ := (ht.and (meet ha hc (hm a) hmem (hn a) hb₁)).exists
  exact hb'' n hn' a hp he'

theorem Tracks.unique (H : Tracks l A B m) (ha : Admissible Ω)
    (hc : ∀ᶠ n in l, Covers Ω (B n)) (a : ↥A) {f : X → Plane}
    (hf : ∀ᶠ n in l, f n ∈ B n) (ht : Tendsto f l (𝓝 a.val)) :
    ∀ᶠ n in l, m n a = f n :=
  meet ha hc (H.mem a) hf (H.near a) ht

end PlanarTiling.Sites
