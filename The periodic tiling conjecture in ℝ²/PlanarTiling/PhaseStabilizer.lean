import PlanarTiling.PhaseHull

/-! Constant translations stabilizing a sequence hull form a closed
subgroup. Negatives are obtained by two compact limits of multiples. -/
noncomputable section
namespace PlanarTiling.Phase
open Function Set Filter Topology
variable {a b : T} {f g : Seq}

theorem constants_closed (f : Seq) : IsClosed {a | plus a f ∈ hull f} := by
  have hc : Continuous (fun a => plus a f) :=
    continuous_pi fun _ => continuous_const.add continuous_id
  exact (hull_closed f).preimage hc

theorem constants_add (ha : plus a f ∈ hull f) (hb : plus b f ∈ hull f) :
    plus (a+b) f ∈ hull f := by
  have he : plus b (plus a f) = plus (a+b) f := by
    funext n
    simp only [plus,add_assoc]
  rw [← he]
  exact hull_plus hb ha

theorem constants_neg (ha : plus a f ∈ hull f) : plus (-a) f ∈ hull f := by
  have hm (n : ℕ) : plus (n • a) f ∈ hull f := by
    induction n with
    | zero =>
      rw [zero_smul,show plus 0 f = f from funext fun _ => add_zero _]
      exact hull_self f
    | succ n ih =>
      rw [succ_nsmul]
      exact constants_add ih ha
  obtain ⟨b,hb⟩ := tail_limit (fun n => n • a)
  have hh (k : ℕ) : plus (b-((k • a)+a)) f ∈ hull f := by
    apply (constants_closed f).mem_of_tendsto (hb.sub (tendsto_const_nhds (x := k • a + a)))
    filter_upwards [(eventually_ge_atTop (k+1)).filter_mono tailU_le] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_nsmul,succ_nsmul,add_sub_cancel_left]
    exact hm _
  have hn := (constants_closed f).mem_of_tendsto
    ((tendsto_const_nhds (x := b)).sub (hb.add (tendsto_const_nhds (x := a))))
    (Eventually.of_forall hh)
  simpa only [mem_setOf_eq,sub_add_eq_sub_sub,sub_self,zero_sub] using hn

theorem constants_sub (ha : plus a f ∈ hull f) (hb : plus b f ∈ hull f) :
    plus (a-b) f ∈ hull f := by
  rw [sub_eq_add_neg]
  exact constants_add ha (constants_neg hb)

theorem constants_descend (hg : g ∈ hull f) (h : plus a g ∈ hull f)
    (hr : deriv f ∈ hull (deriv g)) : plus a f ∈ hull f := by
  obtain ⟨y,hy,he⟩ := hull_lift hr
  obtain ⟨b,rfl⟩ := same_deriv he
  have hm : plus (b+a) f ∈ hull f := by
    have he' : plus (b+a) f = plus a (plus b f) := by
      funext n
      simp only [plus,add_assoc]
    rw [he']
    exact hull_plus h hy
  simpa only [add_sub_cancel_left] using constants_sub hm (hull_sub hg hy)

theorem constants_linear (ha : addOrderOf a = 0) (he : deriv f = fun _ => a) :
    ∀ c, plus c f ∈ hull f := by
  have he' : ∀ n : ℤ, f n = n • a + f 0 := by
    intro n
    have hg : deriv (fun i => i • a) = deriv f := by
      rw [he]
      funext i
      simp only [deriv,add_smul,one_zsmul,add_sub_cancel_left]
    obtain ⟨b,hb⟩ := same_deriv hg
    have h1 := congrFun hb n
    have h0 := congrFun hb 0
    simp only [plus,zero_smul] at h0 h1
    rw [h1]
    calc
      f n = f n + 0 := (add_zero _).symm
      _ = _ := by rw [h0]; abel
  have hs : range (fun m : ℤ => m • a) ⊆ {c | plus c f ∈ hull f} := by
    rintro _ ⟨m,rfl⟩
    have heq : plus (m • a) f = shift m f := by
      funext i
      rw [plus,shift,he' i,he' (i+m),add_smul]
      abel
    change plus (m • a) f ∈ hull f
    rw [heq]
    exact hull_shift f m
  exact fun c => closure_minimal hs (constants_closed f) (rotation ha c)

end PlanarTiling.Phase
