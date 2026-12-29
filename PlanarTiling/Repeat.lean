import PlanarTiling.StripIndex

/-! Local matching on either side of each seam. The exceptional sets
in the convolution identity are removed at all integer shifts at once. -/
noncomputable section
namespace PlanarTiling.Shift
open Set Function Filter MeasureTheory
variable {Ω : Region} {L : AddSubgroup Plane} {f G : Config} {u a d x : Plane} {R : ℝ}

theorem seam_eq (hb : Binary f) (hs : ParallelSeams (support f) u a d R)
    (hx : |areaMap u (x-a)| < R) : f (x+d) = f x := by
  rw [← hb.lamp_eq]
  by_cases he : x ∈ support f
  · rw [lamp_on he,lamp_on ((hs x hx).mp he)]
  · rw [lamp_off he,lamp_off (mt (hs x hx).mpr he)]

theorem repeat_inside (hd : 0 < areaMap u d) (h : 0 ≤ areaMap u (x-a))
    (h' : areaMap u (x-a) < areaMap u d) : repeatStrip f u a d x = f x := by
  have e := roll_limit hd x a 0 (by simpa using h) (by simpa using h')
  rw [repeatStrip,e,zero_smul,sub_zero]

theorem repeat_d (hd : 0 < areaMap u d) (f : Config) (a : Plane) :
    Invariant (repeatStrip f u a d) d := by
  intro x
  simp only [repeatStrip,roll_transverse hd]

theorem repeat_near (hR : 0 < R) (hd : R < areaMap u d) (hb : Binary f)
    (hs : ParallelSeams (support f) u a d R)
    (h : -R < areaMap u (x-a)) (h' : areaMap u (x-a) < areaMap u d + R) :
    repeatStrip f u a d x = f x := by
  have ht := hR.trans hd
  rcases lt_or_ge (areaMap u (x-a)) 0 with hl|hl
  · have he : areaMap u (x+d-a) = areaMap u (x-a) + areaMap u d := by
      rw [add_sub_right_comm,map_add]
    rw [← repeat_d ht f a x,repeat_inside ht (by rw [he]; linarith) (by rw [he]; linarith)]
    exact seam_eq hb hs (abs_lt.mpr ⟨h,hl.trans hR⟩)
  rcases lt_or_ge (areaMap u (x-a)) (areaMap u d) with hr|hr
  · exact repeat_inside ht hl hr
  have he : areaMap u (x-d-a) = areaMap u (x-a) - areaMap u d := by
    rw [sub_right_comm,map_sub]
  have hm := repeat_d ht f a (x-d)
  rw [sub_add_cancel] at hm
  rw [hm,repeat_inside ht (by rw [he]; linarith) (by rw [he]; linarith)]
  have hz : |areaMap u (x-d-a)| < R := by rw [he,abs_lt]; constructor <;> linarith
  simpa only [sub_add_cancel] using (seam_eq hb hs hz).symm

theorem repeat_local (hR : 0 < R) (hd : R < areaMap u d) (hb : Binary f)
    (hs : ParallelSeams (support f) u a d R)
    (y : Plane) (hy : |areaMap u (x-y)| < R) :
    repeatStrip f u a d y = move f (-(stripIndex u a d x • d)) y := by
  let v := stripIndex u a d x • d
  let z := y + -v
  have h1 := roll_mem (hR.trans hd) a x
  have e : areaMap u (z-a) = areaMap u (roll u a d x-a) - areaMap u (x-y) := by
    rw [← map_sub]
    congr 1
    change y + -v - a = x-v-a-(x-y)
    abel
  have h2 := abs_lt.mp hy
  have he : repeatStrip f u a d z = f z :=
    repeat_near hR hd hb hs (by rw [e]; linarith [h1.1]) (by rw [e]; linarith [h1.2])
  exact (((repeat_d (hR.trans hd) f a).zsmul (stripIndex u a d x)).neg y).symm.trans he

theorem repeat_solves (hR : 0 < R) (hr : ∀ y ∈ Ω, |areaMap u y| < R)
    (hd : R < areaMap u d) (hb : Binary f) (hs : ParallelSeams (support f) u a d R)
    (hp : TargetPeriods L G) (hL : d ∈ L) (hc : Solves Ω f G) :
    Solves Ω (repeatStrip f u a d) G := by
  have h (n : ℤ) : ∀ᵐ x ∂volume, conv (lamp Ω) (move f (-(n • d))) x = G x :=
    hc.moved hp (L.neg_mem (L.zsmul_mem hL n))
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [← hx (stripIndex u a d x)]
  exact conv_local x (fun y hy => repeat_local hR hd hb hs y (hr _ hy))

end PlanarTiling.Shift
