import PlanarTiling.StripFamily

/-! The final assembly in Section 12. A label already periodic, such
as the union of copies of an isolated column, can be used directly.
The other labels are periodized individually by Lemma 12.1. -/
noncomputable section
namespace PlanarTiling.Strip
open Set Function Shift MeasureTheory

def Periodized (Ω : Region) (U : Set ℝ) (T : ℝ) :=
  ∃ A : Region, LocFinite A ∧ Solves Ω (lamp A) (lamp (strip U)) ∧
    ∃ t : ℝ, 0 < t ∧ Period A (0,t) ∧ ∃ n : ℕ, 0 < n ∧ ∃ s : ℝ, Period A (n*T,s)

def Source (Ω : Region) (U : Set ℝ) (T : ℝ) :=
  (∀ x, x ∈ U ↔ x+T ∈ U) ∧ ∃ A : Region, DenseSites A ∧ FLC A ∧
    finiteAbscissae A T ∧ Solves Ω (lamp A) (lamp (strip U))

variable {Ω : Region} {U : Set ℝ} {T : ℝ}

theorem Source.periodize (h : Source Ω U T) (ha : Admissible Ω) (ht : 0 < T) :
    Periodized Ω U T := by
  obtain ⟨hu,A,hd,hf,hr,he⟩ := h
  obtain ⟨A',_,hl,hg,t,ht',hv,n,hn,_,s,hs⟩ := lemma121 ha hd hf ht hr hu he
  exact ⟨A',hl,hg,t,ht',hv,n,hn,s,hs⟩

theorem side_multiple {A : Region} {s : ℝ} {n m : ℕ}
    (hp : Period A (n*T,s)) (hd : n ∣ m) :
    ∃ w : ℝ, Period A (m*T,w) := by
  obtain ⟨d,rfl⟩ := hd
  refine ⟨d*s,?_⟩
  have eq : (d : ℤ) • ((n*T,s) : Plane) = (((n*d : ℕ):ℝ)*T,d*s) := by
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;>
      simp only [zsmul_eq_mul,Int.cast_natCast,Nat.cast_mul]
    ring
  rw [← eq]
  exact hp.int_mul _

variable {I : Type} [Fintype I] {R : I → Set ℝ}

theorem common_layers (ht : 0 < T) (h : ∀ i, Periodized Ω (R i) T) :
    ∃ (N : ℝ) (L : I → Layer N), (∀ i, (L i).Valid Ω) ∧ (∀ i, (L i).U = R i) := by
  classical
  choose A hl he t hp hv n hn s hs using h
  let p := ∏ i, n i
  have hpos : 0 < p := Finset.prod_pos fun i _ => hn i
  have hdiv (i) : n i ∣ p := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  choose w hw using fun i => side_multiple (hs i) (hdiv i)
  exact ⟨p*T,fun i => ⟨A i,R i,t i,w i,mul_pos (by positivity) ht,hp i,hl i,hv i,hw i⟩,
    he,fun i => rfl⟩

theorem combine (ha : Admissible Ω) (ht : 0 < T) (hp : Partition R)
    (h : ∀ i, Source Ω (R i) T ∨ Periodized Ω (R i) T) :
    ∃ Λ, Covers Ω Λ ∧ ∃ P : Presentation, P.Realizes Λ := by
  have hm (i) : Periodized Ω (R i) T := (h i).elim (fun g => g.periodize ha ht) id
  obtain ⟨N,L,hs,hu⟩ := common_layers ht hm
  obtain ⟨p,hc,hi,hv⟩ := strip_pieces L ha hs (by simpa only [hu] using hp)
  exact ⟨_,hc,assemble p hv hi⟩

end PlanarTiling.Strip
