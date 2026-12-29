import PlanarTiling.ColumnLength

/-! The common period holds over every isolated column in every
tiling, even when different tilings provide the original periods. -/
noncomputable section
namespace PlanarTiling.Project
open Set Function Metric Filter Topology MeasureTheory Ray Sites
variable {A B Ω : Region} {p q d : Plane} {R x y b : ℝ} {K : Type*} {c : ↥A → K}
open Relation
variable {S T U : Set ℝ} {a : ℝ}
variable {Z : Set ℝ} {t : ℝ} {I : Type*} {d₀ : I → ℝ}

def SomeColumn (Ω : Region) := ∃ A, Covers Ω A ∧ ∃ b, Isolated Ω (cols A) b

def ColumnPeriod (Ω : Region) (t : ℝ) := 0 < t ∧
  ∀ A, Covers Ω A → ∀ b, Isolated Ω (cols A) b → Repeats (levels A b) t

theorem uniform_of_some (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (he : SomeColumn Ω) : ∃ a, UniformHeight Ω a := by
  obtain ⟨A,hc,b,hi⟩ := he
  exact height_uniform ha hm hc hi

theorem column_period (ha : Admissible Ω) (hm : MeasurableSet Ω) :
    ∃ t, ColumnPeriod Ω t := by
  classical
  by_cases he : SomeColumn Ω
  · obtain ⟨a,ha'⟩ := uniform_of_some ha hm he
    obtain ⟨P,hP,hp,h⟩ := edge_steps ha hm
    let S := {t ∈ P | ∃ n : ℕ, 0 < n ∧ n*a = t}
    have hf : S.Finite := hP.subset (fun _ ht => ht.1)
    obtain ⟨q,hq,heq⟩ := Average.simultaneously hf.toFinset
      (fun t k => ∃ m : ℕ, k*a = m*t) (by
        intro t ht
        obtain ⟨n,hn,he'⟩ := (hf.mem_toFinset.mp ht).2
        exact ⟨n,hn,1,by rw [Nat.cast_one,one_mul,he']⟩)
      (by
        rintro t _ n k ⟨m,he'⟩
        exact ⟨k*m,by rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,he',mul_assoc]⟩)
    refine ⟨q*a,mul_pos (by positivity) ha'.1,?_⟩
    intro A hc b hi
    obtain ⟨t,ht,hr⟩ := h A hc _ hi b (singleton_edge b)
    obtain ⟨m,he'⟩ := heq t (hf.mem_toFinset.mpr
      ⟨ht,period_ratio ha hm ha' hc hi (hp _ ht) hr⟩)
    intro y
    rw [he']
    simpa only [Int.cast_natCast] using hr.int y (m:ℤ)
  exact ⟨1,one_pos,fun A hc b hi => (he ⟨A,hc,b,hi⟩).elim⟩

theorem split_or_two (ha : Admissible Ω) (hm : MeasurableSet Ω)
    (hs : Splits Ω axis) :
    (∃ A, Covers Ω A ∧ TwoLong Ω (cols A)) ∨
      ∃ A, Covers Ω A ∧ LocFinite (cols A) ∧ ∃ b, Isolated Ω (cols A) b := by
  obtain ⟨_,A,hc,c,⟨a,b,hn⟩,hp⟩ := hs
  have hl := columns_local ha hc hp ⟨a,b,hn⟩
  rcases column_cases ha hm hc (col_mem a) with h|h
  · exact Or.inr ⟨A,hc,hl,_,h⟩
  rcases column_cases ha hm hc (col_mem b) with g|g
  · exact Or.inr ⟨A,hc,hl,_,g⟩
  left
  refine ⟨A,hc,_,h,_,g,?_⟩
  intro he
  exact hn (((coherent_iff hm hc).mpr hp).on_component hm ha
    (he.symm ▸ member_self Ω (col_mem b)))

end PlanarTiling.Project
