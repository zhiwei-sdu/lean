import PlanarTiling.Plane

/-! Last step of Section 12: synchronization and refinement of a finite
family of lattice cosets. The decomposition itself is an explicit hypothesis. -/

noncomputable section
open Set
namespace PlanarTiling

/-- Two positive values from the grids tⱼ⁻¹ ℕ and tᵢ⁻¹ ℕ agree at a point.
The existence of that point comes from the nonzero integral in Section 12. -/
def CrossValues {n : ℕ} (t : Fin n → ℝ) : Prop :=
  ∀ i j, ∃ a b : ℕ, 0 < (a:ℝ) / t j ∧ (a:ℝ) / t j = (b:ℝ) / t i

theorem synchronize {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ)
    (ht : ∀ i, 0 < t i) (h : CrossValues t) :
    ∃ (T : ℝ) (d : Fin n → ℕ), 0 < T ∧ (∀ i, 0 < d i) ∧
      ∀ i, (d i : ℝ) * t i = T := by
  classical
  let o : Fin n := ⟨0,hn⟩
  choose a b hp he using fun i => h i o
  have hb (i) : 0 < b i := by
    have ha := hp i
    rw [he i] at ha
    by_contra hneg
    have : b i = 0 := by omega
    simp [this] at ha
  let p := ∏ i, b i
  have hpos : 0 < p := Finset.prod_pos (fun i _ => hb i)
  have hp' : 0 < (p:ℝ)*t o := mul_pos (by exact_mod_cast hpos) (ht o)
  let d (i) := a i * (p / b i)
  have eq (i) : (d i : ℝ) * t i = (p:ℝ)*t o := by
    have hdiv : b i ∣ p := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    have hr := (div_eq_div_iff (ht o).ne' (ht i).ne').mp (he i)
    calc
      _ = ((a i:ℝ) * t i) * ((p / b i : ℕ):ℝ) := by unfold d; rw [Nat.cast_mul]; ring
      _ = (((b i * (p/b i) : ℕ) : ℝ)) * t o := by rw [hr,Nat.cast_mul]; ring
      _ = _ := by rw [Nat.mul_div_cancel' hdiv]
  refine ⟨_, d, hp', ?_, eq⟩
  intro i
  by_contra hneg
  have h0 : d i = 0 := by omega
  rw [← eq i, h0] at hp'
  simp at hp'

/-- A coset index, together with a residue of its first integer coordinate. -/
abbrev Refined {n : ℕ} (d : Fin n → ℕ) := Σ i, Fin (d i)

def regroup {n : ℕ} (d : Fin n → ℕ) :
    Refined d × ℤ × ℤ → Fin n × ℤ × ℤ
  | (⟨i,r⟩,a,b) => (i,(r.val : ℤ) + (d i : ℤ)*a,b)

theorem regroup_bijective {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    Function.Bijective (regroup d) := by
  constructor
  · rintro ⟨⟨i,r⟩,a,b⟩ ⟨⟨j,s⟩,x,y⟩ h
    have e : i = j := congrArg Prod.fst h
    subst j
    change (i,(r.val : ℤ)+(d i : ℤ)*a,b) = (i,(s.val : ℤ)+(d i : ℤ)*x,y) at h
    obtain ⟨_,ha,rfl⟩ := Prod.mk_inj.mp h |>.imp_right Prod.mk_inj.mp
    have hp : (0:ℤ) < d i := by exact_mod_cast hd i
    have er := (Int.ediv_emod_unique (a := (s.val:ℤ) + d i*x) (q := a) (r := r.val) hp).mpr
      ⟨ha, by omega, by exact_mod_cast r.isLt⟩
    have es := (Int.ediv_emod_unique (a := (s.val:ℤ) + d i*x) (q := x) (r := s.val) hp).mpr
      ⟨rfl, by omega, by exact_mod_cast s.isLt⟩
    have eq : a = x := er.1.symm.trans es.1
    have esr : r = s := Fin.ext (Int.ofNat_inj.mp (er.2.symm.trans es.2))
    rw [eq, esr]
  · rintro ⟨i,z,b⟩
    have hp : (0:ℤ) < d i := by exact_mod_cast hd i
    have hr := Int.emod_nonneg z hp.ne'
    let r : Fin (d i) := ⟨(z % (d i:ℤ)).toNat, (Int.toNat_lt hr).mpr (Int.emod_lt_of_pos z hp)⟩
    refine ⟨(⟨i,r⟩, z / (d i : ℤ), b), ?_⟩
    simp only [regroup, r, Int.toNat_of_nonneg hr, Int.emod_add_mul_ediv]

structure Pieces where
  n : ℕ
  positive : 0 < n
  dir : Plane
  w : Plane
  orthogonal : dir.1 * w.1 + dir.2 * w.2 = 0
  independent : det dir w ≠ 0
  t : Fin n → ℝ
  tpos : ∀ i, 0 < t i
  offset : Fin n → Plane
  shift : Fin n → ℝ

def Pieces.point (p : Pieces) (q : Fin p.n × ℤ × ℤ) : Plane :=
  p.offset q.1 + q.2.1 • (p.t q.1 • p.dir) +
    q.2.2 • (p.w + p.shift q.1 • p.dir)

theorem assemble (p : Pieces) (hc : CrossValues p.t) (hi : Function.Injective p.point) :
    ∃ P : Presentation, P.Realizes (range p.point) := by
  obtain ⟨T,d,ht,hd,he⟩ := synchronize p.positive p.t p.tpos hc
  let o : Fin p.n := ⟨0,p.positive⟩
  let e := (Fintype.equivFin (Refined d)).symm
  let P : Presentation := {
    n := Fintype.card (Refined d)
    positive := Fintype.card_pos_iff.mpr ⟨⟨o,⟨0,hd o⟩⟩⟩
    u := T • p.dir
    w := p.w
    orthogonal := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc, ← mul_add]
      rw [p.orthogonal,mul_zero]
    independent := by
      have eq : det (T • p.dir) p.w = T * det p.dir p.w := by
        simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [eq]
      exact mul_ne_zero ht.ne' p.independent
    offset := fun j => p.offset (e j).1 + ((e j).2.val : ℤ) • (p.t (e j).1 • p.dir)
    shear := fun j => p.shift (e j).1 / T }
  let E := Equiv.prodCongr e (Equiv.refl (ℤ × ℤ))
  let f := regroup d ∘ E
  have bij : Function.Bijective f := (regroup_bijective d hd).comp E.bijective
  have eq : P.point = p.point ∘ f := by
    funext q
    obtain ⟨j,a,b⟩ := q
    have hs : (p.shift (e j).1 / T) • T • p.dir = p.shift (e j).1 • p.dir := by
      rw [smul_smul, div_mul_cancel₀ _ ht.ne']
    have hu : ((d (e j).1 : ℤ) * a) • p.t (e j).1 • p.dir = a • T • p.dir := by
      rw [mul_comm, mul_smul]
      congr 1
      rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_smul, he]
    change p.offset (e j).1 + ((e j).2.val : ℤ) • (p.t (e j).1 • p.dir) +
      a • (T • p.dir) + b • (p.w + (p.shift (e j).1 / T) • T • p.dir) =
      p.offset (e j).1 + (((e j).2.val : ℤ) + (d (e j).1 : ℤ) * a) •
      (p.t (e j).1 • p.dir) + b • (p.w + p.shift (e j).1 • p.dir)
    rw [add_zsmul,hu,hs,add_assoc (p.offset _)]
  refine ⟨P, ?_⟩
  unfold Presentation.Realizes
  rw [eq,bij.surjective.range_comp]
  exact ⟨hi.comp bij.injective,rfl⟩

def Decomposition : Prop :=
  ∀ Ω, Tile Ω → ∃ p : Pieces, Covers Ω (range p.point) ∧
    Function.Injective p.point ∧ CrossValues p.t

theorem A_of_decomposition (h : Decomposition) : TheoremA := by
  intro Ω ht
  obtain ⟨p,hc,hi,hv⟩ := h Ω ht
  exact ⟨_,hc,assemble p hv hi⟩

end PlanarTiling
