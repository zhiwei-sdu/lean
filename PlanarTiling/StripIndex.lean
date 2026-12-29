import PlanarTiling.Seams

/-! The floor function uses half-open strips. At an exact seam the
right-hand strip is chosen. -/
noncomputable section
namespace PlanarTiling.Shift
open Function Set

def stripIndex (u a d x : Plane) : ℤ := ⌊areaMap u (x-a) / areaMap u d⌋

def roll (u a d x : Plane) : Plane := x - stripIndex u a d x • d

def repeatStrip (f : Config) (u a d : Plane) : Config := fun x => f (roll u a d x)

variable {u a d x : Plane} {f : Config}

theorem index_iff (hd : 0 < areaMap u d) (n : ℤ) :
    stripIndex u a d x = n ↔
      0 ≤ areaMap u (x-n • d-a) ∧ areaMap u (x-n • d-a) < areaMap u d := by
  rw [stripIndex,Int.floor_eq_iff,le_div_iff₀ hd,div_lt_iff₀ hd]
  simp only [map_sub,map_zsmul]
  simp only [zsmul_eq_mul]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem roll_mem (hd : 0 < areaMap u d) (a x : Plane) :
    0 ≤ areaMap u (roll u a d x-a) ∧ areaMap u (roll u a d x-a) < areaMap u d :=
  (index_iff hd _).mp rfl

theorem roll_transverse (hd : 0 < areaMap u d) (a x : Plane) :
    roll u a d (x+d) = roll u a d x := by
  have he : stripIndex u a d (x+d) = stripIndex u a d x + 1 := by
    rw [index_iff hd,add_zsmul,one_zsmul,add_sub_add_right_eq_sub]
    exact roll_mem hd a x
  rw [roll,he,add_zsmul,one_zsmul,add_sub_add_right_eq_sub]
  rfl

theorem roll_along (u a d x : Plane) : roll u a d (x+u) = roll u a d x + u := by
  have he : stripIndex u a d (x+u) = stripIndex u a d x := by
    simp only [stripIndex,map_sub,map_add,area_self,add_zero]
  rw [roll,roll,he,add_sub_right_comm]

theorem repeated_periods (hu : Invariant f u) (hd : 0 < areaMap u d) (a : Plane) :
    Invariant (repeatStrip f u a d) u ∧ Invariant (repeatStrip f u a d) d := by
  constructor
  · intro x
    simp only [repeatStrip,roll_along,hu _]
  · intro x
    simp only [repeatStrip,roll_transverse hd]

theorem repeated_countable (hf : (support f).Countable) (u a d : Plane) :
    (support (repeatStrip f u a d)).Countable := by
  apply (countable_iUnion (fun n : ℤ => hf.image (fun y => y+n • d))).mono
  intro x hx
  exact mem_iUnion.mpr ⟨stripIndex u a d x,roll u a d x,hx,sub_add_cancel _ _⟩

theorem Binary.repeated (hf : Binary f) (u a d : Plane) : Binary (repeatStrip f u a d) :=
  fun x => hf (roll u a d x)

theorem roll_limit (hd : 0 < areaMap u d) (x a : Plane) (n : ℤ)
    (h : 0 ≤ areaMap u (x-n • d-a)) (h' : areaMap u (x-n • d-a) < areaMap u d) :
    roll u a d x = x-n • d := by
  rw [roll,(index_iff hd n).mpr ⟨h,h'⟩]

end PlanarTiling.Shift
