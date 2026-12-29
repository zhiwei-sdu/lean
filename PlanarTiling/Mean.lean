import PlanarTiling.PhaseCircle

/-! A single choice of limits of Cesàro averages. We use the mean
only on bounded real sequences and prove all its properties there. -/
noncomputable section
namespace PlanarTiling.Average
open Set Function Filter Topology
variable {X Y ι : Type*}

def Bdd (f : X → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C
def avg (f : ℤ → ℝ) (m : ℕ) := (∑ i ∈ Finset.range m, f i) / (m:ℝ)
def mean (f : ℤ → ℝ) := limUnder (tailU : Filter ℕ) (avg f)

theorem Bdd.const (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|,fun _ => le_rfl⟩

theorem Bdd.comp {f : X → ℝ} (h : Bdd f) (g : Y → X) : Bdd (fun y => f (g y)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun y => hC _⟩

theorem Bdd.add {f g : X → ℝ} (h : Bdd f) (k : Bdd g) : Bdd (fun x => f x + g x) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  exact ⟨C+D,fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.sub {f g : X → ℝ} (h : Bdd f) (k : Bdd g) : Bdd (fun x => f x - g x) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  exact ⟨C+D,fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.sum (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Bdd.const (X := X) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {f g : ℤ → ℝ}

theorem avg_const (c : ℝ) {n : ℕ} (hn : 0 < n) : avg (fun _ => c) n = c := by
  simp only [avg,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

theorem avg_mono (h : ∀ i, f i ≤ g i) (n : ℕ) : avg f n ≤ avg g n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)

theorem mean_bound {a b : ℝ} (h : ∀ i, f i ∈ Icc a b) :
    mean f ∈ Icc a b ∧ Tendsto (avg f) (tailU : Filter ℕ) (𝓝 (mean f)) := by
  have he : ∀ᶠ n in (tailU : Filter ℕ), avg f n ∈ Icc a b := by
    filter_upwards [(eventually_gt_atTop 0).filter_mono tailU_le] with n hn
    have h1 := avg_mono (f := fun _ => a) (g := f) (fun i => (h i).1) n
    have h2 := avg_mono (f := f) (g := fun _ => b) (fun i => (h i).2) n
    rw [avg_const a hn] at h1
    rw [avg_const b hn] at h2
    exact ⟨h1,h2⟩
  obtain ⟨x,hx,ht⟩ := compact_limit isCompact_Icc tailU _ he
  rw [mean,ht.limUnder_eq]
  exact ⟨hx,ht⟩

theorem Bdd.limit (h : Bdd f) : Tendsto (avg f) (tailU : Filter ℕ) (𝓝 (mean f)) := by
  obtain ⟨C,hC⟩ := h
  exact (mean_bound (f := f) (a := -C) (b := C) (fun i => abs_le.mp (hC i))).2

theorem mean_const (c : ℝ) : mean (fun _ => c) = c :=
  le_antisymm (mean_bound (f := fun _ => c) (a := c) (b := c)
    (fun _ => ⟨le_rfl,le_rfl⟩)).1.2
    (mean_bound (f := fun _ => c) (a := c) (b := c) (fun _ => ⟨le_rfl,le_rfl⟩)).1.1

theorem mean_mono (hf : Bdd f) (hg : Bdd g) (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  le_of_tendsto_of_tendsto' hf.limit hg.limit (avg_mono h)

theorem mean_add (hf : Bdd f) (hg : Bdd g) :
    mean (fun n => f n+g n) = mean f + mean g := by
  apply Tendsto.limUnder_eq
  unfold avg
  simpa only [avg,Finset.sum_add_distrib,add_div] using hf.limit.add hg.limit

theorem mean_sub (hf : Bdd f) (hg : Bdd g) :
    mean (fun n => f n-g n) = mean f - mean g := by
  apply Tendsto.limUnder_eq
  unfold avg
  simpa only [avg,Finset.sum_sub_distrib,sub_div] using hf.limit.sub hg.limit

theorem mean_sum (s : Finset ι) {u : ι → ℤ → ℝ} (h : ∀ i ∈ s, Bdd (u i)) :
    mean (fun n => ∑ i ∈ s, u i n) = ∑ i ∈ s, mean (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,mean_const]
  | @insert i s hi ih =>
    have hs j hj := h j (Finset.mem_insert_of_mem (s := s) hj)
    simp only [Finset.sum_insert hi]
    rw [mean_add (h i (Finset.mem_insert_self _ _)) (Bdd.sum _ hs),ih hs]

end PlanarTiling.Average
