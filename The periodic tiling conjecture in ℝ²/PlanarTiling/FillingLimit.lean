import PlanarTiling.ExtremeMean

/-! Exact pointwise limits along a common ultrafilter. A fixed site
or row equation only tests finitely many entries. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Filter Shift

def Agrees (l : Filter ℤ) (u : Plane) (f g : Weight) : Prop :=
  ∀ x, ∀ᶠ n in l, f (x+n • u) = g x

variable {l : Filter ℤ} {u d : Plane} {C : Board} {f g : Weight}

theorem agree_exists (hf : (range f).Finite) (l : Ultrafilter ℤ) (u : Plane) :
    ∃ g, Agrees l u f g := by
  have h (x : Plane) := eventually_constant hf l (trace f x u) (fun _ => mem_range_self _)
  choose g hg using h
  exact ⟨g,hg⟩

theorem Agrees.sum (h : Agrees l u f g) (s : Finset Plane) (z : Plane) :
    ∀ᶠ n in l, ∑ a ∈ s, f (a+z+n • u) = ∑ a ∈ s, g (a+z) := by
  have he : ∀ᶠ n in l, ∀ a ∈ s, f (a+z+n • u) = g (a+z) :=
    s.finite_toSet.eventually_all.mpr fun _ _ => h _
  exact he.mono fun _ hn => Finset.sum_congr rfl hn

namespace Agrees
variable [l.NeBot] (h : Agrees l u f g)
include h

theorem support_subset (hs : support f ⊆ C.E) (hu : u ∈ C.allowed) : support g ⊆ C.E := by
  intro x hx
  obtain ⟨n,hn⟩ := (h x).exists
  exact (hu.1.int_mul n x).mpr (hs (show f (x+n • u) ≠ 0 by rwa [hn]))

theorem pass (A : ℝ → Prop) (ha : ∀ x, A (f x)) (x : Plane) : A (g x) := by
  obtain ⟨n,hn⟩ := (h x).exists
  exact hn ▸ ha (x+n • u)

theorem periodic {Y : Type*} (φ : ℝ → Y) (hp : Periodic (fun x => φ (f x)) d) :
    Periodic (fun x => φ (g x)) d := by
  intro x
  obtain ⟨n,h1,h2⟩ := ((h (x+d)).and (h x)).exists
  rw [add_right_comm] at h1
  simpa only [h1,h2] using hp (x+n • u)

theorem meets (hc : C.Meets f) (hu : u ∈ C.allowed) : C.Meets g := by
  intro x z hz
  obtain ⟨n,hn⟩ := (h.sum (C.sites x) z).exists
  rw [← hn]
  simpa only [add_assoc] using hc x _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hu n))

theorem rows {v : Plane} (hc : C.RowStable v d f) (hu : u ∈ C.allowed) :
    C.RowStable v d g := by
  intro x t z hz
  obtain ⟨n,h1,h2⟩ := ((h.sum (C.row x v t) (z+d)).and (h.sum (C.row x v t) z)).exists
  simp only [← add_assoc,add_right_comm _ d (n • u)] at h1
  rw [← h1,← h2]
  simpa only [add_assoc] using hc x t _ (C.allowed.add_mem hz (C.allowed.zsmul_mem hu n))

end Agrees

variable {s : Finset Plane} {v : Plane → Plane} {b b' : Weight} {H H' : Plane → Weight}

theorem Filling.limit [l.NeBot] (F : Filling C s v d b H) (hu : u ∈ C.allowed)
    (hb : Agrees l u b b') (hh : ∀ i ∈ s, Agrees l u (H i) (H' i)) :
    Filling C s v d b' H' := by
  refine ⟨hb.pass Bit F.binary,hb.support_subset F.sites hu,hb.meets F.meets hu,F.step,
    F.transverse,F.permit,F.shared,fun i hi => (hh i hi).pass _ (F.band i hi),
    fun i hi => (hh i hi).support_subset (F.grid i hi) hu,
    fun i hi => (hh i hi).periodic id (F.along i hi),
    fun i hi => (hh i hi).periodic Phase.frac (F.modulo i hi),
    fun i hi => (hh i hi).rows (F.rows i hi) hu,?_⟩
  intro e he x
  have h (y : Plane) : ∀ᶠ n in l, ∀ i ∈ s, H i (y+n • u) = H' i y :=
    s.finite_toSet.eventually_all.mpr fun i hi => hh i hi y
  obtain ⟨n,h1,h2,h3,h4⟩ :=
    ((hb (x+e)).and ((hb x).and ((h (x+e)).and (h x)))).exists
  rw [← h1,← h2,add_right_comm,F.variation e he]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [add_right_comm,h3 _ hi,h4 _ hi]

end PlanarTiling.Average
