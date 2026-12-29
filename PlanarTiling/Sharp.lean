import PlanarTiling.TemplateCount

/-! Closure of Sections 2–6. The counting and corner arguments start
with an arbitrary complement. The existence argument uses only the
complement obtained from matching, with no geometric hypothesis. -/
noncomputable section
namespace PlanarTiling
open Masks IntegerLevel Construction Cycle

theorem mask_sub (s : List ℕ) (f g : SeqZ) (n : ℕ) :
    maskAt s (fun i => f i - g i) n = maskAt s f n - maskAt s g n := by
  induction s with
  | nil => simp [maskAt]
  | cons a s ih => rw [maskAt,maskAt,maskAt,ih]; ring

variable {Λ : Region}

theorem large_vertical {h : ℝ} (hh : 0 < h) (hp : Period Λ (0,h)) :
    ∃ t : ℝ, 2 < t ∧ Period Λ (0,t) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/h)
  refine ⟨(n:ℝ)*h,(div_lt_iff₀ hh).mp hn,?_⟩
  have he : (n:ℤ) • ((0,h):Plane) = (0,(n:ℝ)*h) := by ext <;> simp [zsmul_eq_mul]
  exact he ▸ hp.int_mul (n:ℤ)

theorem cell_of_full (hc : Covers starTile Λ) (hf : Full Λ) :
    Nonempty (Cell Λ) := by
  obtain ⟨h,hh,hp⟩ := Corner.vertical_of_full hc hf
  obtain ⟨t,ht,hq⟩ := large_vertical hh hp
  obtain ⟨B,_⟩ := make_cell hc hf ht hq
  exact ⟨B⟩

/-- Every short period is the difference of two sufficiently tall ones. -/
theorem orbits_of_full (hc : Covers starTile Λ) (hf : Full Λ) : OrbitData Λ := by
  intro h hh hp
  obtain ⟨t,ht,hq⟩ := large_vertical hh hp
  have hq' : Period Λ (0,t+h) := by simpa using hq.add hp
  obtain ⟨B,eB⟩ := make_cell hc hf ht hq
  obtain ⟨C,eC⟩ := make_cell hc hf (show 2 < t+h by linarith) hq'
  have H (u : Bool) (n : ℕ) :
      (maskAt (cols u) (fun i => C.seq i - B.seq i) n:ℝ) = D*h := by
    rw [mask_sub,C.on_orbit hc,B.on_orbit hc,Int.cast_sub,
      C.level_eq hc,B.level_eq hc,eC,eB]
    ring
  exact ⟨fun i => C.seq i - B.seq i,fun n => ⟨H false n,H true n⟩⟩

theorem edges_of_full (hc : Covers starTile Λ) (hf : Full Λ) : EdgeData Λ := by
  obtain ⟨B⟩ := cell_of_full hc hf
  exact B.edge_data hc

theorem star_reduction : GeometricReduction starTile :=
  fun _ hc hf => ⟨orbits_of_full hc hf,edges_of_full hc hf⟩

theorem star_no_full : ∀ Γ, Covers starTile Γ → ¬ Full Γ :=
  no_full_of_reduction star_reduction

theorem star_sharp : SharpExample starTile := by
  obtain ⟨Γ,hc,hp,_,_⟩ := rank_one_example
  exact ⟨star_admissible,star_rectangles,star_area,⟨Γ,hc,hp⟩,star_no_full⟩

theorem theoremB : TheoremB := ⟨starTile,star_sharp⟩

theorem not_problem184 : ¬ Problem184 := B_refutes_184 theoremB

theorem star_best : IsGreatest (ranks starTile) 1 := by
  obtain ⟨Γ,hc,_,_,hr⟩ := rank_one_example
  refine ⟨⟨Γ,hc,hr⟩,?_⟩
  rintro _ ⟨L,hL,rfl⟩
  simp only [periodRank,if_neg (star_no_full L hL)]
  split <;> decide

end PlanarTiling
