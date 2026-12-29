import PlanarTiling.QuietSequence
import PlanarTiling.RepeatedRows
import PlanarTiling.Targets

/-! Directional means of real weights on the plane. The mean is
translation invariant in its direction and commutes with every
finite difference, including differences in other directions. -/
noncomputable section
namespace PlanarTiling.Average
open Function Set Shift
abbrev Weight := Plane → ℝ
def realOf (B : Config) : Weight := fun x => (B x : ℝ)
def trace (f : Weight) (x u : Plane) : Series := fun n => f (x+n • u)
def project (u : Plane) (f : Weight) : Weight := fun x => mean (trace f x u)
def fall (u : Plane) (f : Weight) : Weight := fun x => f x - f (x+u)

variable {u d : Plane} {f g : Weight} {B : Config}

theorem Bdd.realOf (h : Limited B) : Bdd (Average.realOf B) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun x => ?_⟩
  change |(B x : ℝ)| ≤ (M:ℝ)
  have he := Int.ofNat_le.mpr (hM x)
  rw [Int.natCast_natAbs] at he
  exact_mod_cast he

theorem Bdd.trace (h : Bdd f) (x u : Plane) : Bdd (Average.trace f x u) :=
  h.comp (fun n : ℤ => x+n • u)

theorem Bdd.project (h : Bdd f) (u : Plane) : Bdd (Average.project u f) := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M,fun x => abs_le.mpr (mean_bound (a := -M) (b := M) (f := Average.trace f x u)
    (fun _ => abs_le.mp (hM _))).1⟩

theorem Bdd.fall (h : Bdd f) (u : Plane) : Bdd (Average.fall u f) :=
  h.sub (h.comp (· + u))

theorem project_sub (hf : Bdd f) (hg : Bdd g) (u : Plane) :
    project u (f-g) = project u f - project u g :=
  funext fun x => mean_sub (hf.trace x u) (hg.trace x u)

theorem project_fall (hf : Bdd f) (u d : Plane) :
    project u (fall d f) = fall d (project u f) := by
  funext x
  simpa only [project,fall,trace,add_right_comm x d] using
    mean_sub (hf.trace x u) (hf.trace (x+d) u)

theorem project_period (hf : Bdd f) (u : Plane) : Periodic (project u f) u := by
  intro x
  have he : trace f (x+u) u = fun n => trace f x u (n+1) := by
    funext n
    simp only [trace,add_smul,one_zsmul,← add_assoc,add_right_comm x u]
  rw [project,he,mean_step (hf.trace x u)]
  rfl

theorem project_keep (hd : Periodic f d) (u : Plane) : Periodic (project u f) d := by
  intro x
  have he : trace f (x+d) u = trace f x u :=
    funext fun n => by rw [trace,add_right_comm,hd _]; rfl
  exact congrArg mean he

theorem project_fixed (h : Periodic f u) : project u f = f := by
  funext x
  have he : trace f x u = fun _ => f x := funext fun n => h.zsmul n x
  rw [project,he,mean_const]

theorem fall_trace (x d : Plane) :
    Semiconj (fun f : Weight => trace f x d) (fall d) drop1 := by
  intro f
  funext n
  simp only [trace,fall,drop1,add_smul,one_zsmul,add_assoc]

theorem real_period (h : Invariant B u) : Periodic (realOf B) u :=
  fun x => congrArg Int.cast (h x)

theorem period_span (hu : Periodic f u) (hd : Periodic f d) {p : Plane}
    (hp : p ∈ lattice u d) : Periodic f p := by
  obtain ⟨a,b,rfl⟩ := hp
  exact (hu.zsmul a).add_period (hd.zsmul b)

end PlanarTiling.Average
