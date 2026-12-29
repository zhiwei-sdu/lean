import PlanarTiling.Signed

/-! Direct comparison with the indicator-sum statement in the paper.
The extended nonnegative sum cannot mask divergent positive multiplicities. -/
noncomputable section
namespace PlanarTiling
open Set MeasureTheory Filter Function
open scoped Pointwise

def multiplicity (Ω Λ : Region) (x : Plane) : ENNReal :=
  ∑' a : ↥Λ, Ω.indicator (fun _ => (1:ENNReal)) (x-a.val)

theorem multiplicity_one (Ω Λ : Region) (x : Plane) :
    multiplicity Ω Λ x = 1 ↔ ∃! a, a ∈ Λ ∧ x-a ∈ Ω := by
  classical
  let f := fun a : ↥Λ => Ω.indicator (fun _ => (1:ENNReal)) (x-a.val)
  constructor
  · intro h
    have hs : ∃ a : ↥Λ, x-a.val ∈ Ω := by
      by_contra! hn
      have e : multiplicity Ω Λ x = 0 :=
        ENNReal.tsum_eq_zero.mpr fun a => indicator_of_notMem (hn a) _
      exact zero_ne_one (e.symm.trans h)
    obtain ⟨a,ha⟩ := hs
    refine ⟨a.val,⟨a.property,ha⟩,?_⟩
    rintro b ⟨hb,hb'⟩
    by_contra he
    let c : ↥Λ := ⟨b,hb⟩
    have hc : c ≠ a := fun e => he (congrArg Subtype.val e)
    have hi := (ENNReal.sum_le_tsum (f := f) {c,a}).trans h.le
    rw [Finset.sum_pair hc] at hi
    have h1 : f a = 1 := indicator_of_mem ha _
    have h2 : f c = 1 := indicator_of_mem hb' _
    rw [h1,h2] at hi
    norm_num at hi
  · rintro ⟨a,⟨ha,hx⟩,hu⟩
    unfold multiplicity
    rw [tsum_eq_single (⟨a,ha⟩ : ↥Λ)]
    · exact indicator_of_mem hx _
    intro b hn
    exact indicator_of_notMem (fun he => hn (Subtype.ext (hu _ ⟨b.property,he⟩))) _

theorem covers_iff_sum (Ω Λ : Region) :
    Covers Ω Λ ↔ Λ.Countable ∧ ∀ᵐ x ∂volume, multiplicity Ω Λ x = 1 := by
  simp only [Covers,multiplicity_one]

namespace Shift

theorem conv_finite {F M : Config} (hb : Bornology.IsBounded (support F))
    (hl : LocFinite (support M)) (x : Plane) :
    (support (fun a => M a * F (x-a))).Finite := by
  apply (hl _ ((finite_singleton x).isBounded.sub hb)).subset
  intro a ha
  exact ⟨left_ne_zero_of_mul ha,⟨x,mem_singleton _,x-a,right_ne_zero_of_mul ha,sub_sub_cancel _ _⟩⟩

theorem conv_sub {F M N : Config} (hb : Bornology.IsBounded (support F))
    (hl : LocFinite (support M)) (hk : LocFinite (support N)) (x : Plane) :
    conv F (M-N) x = conv F M x - conv F N x := by
  simp only [conv,Pi.sub_apply,sub_mul]
  exact finsum_sub_distrib (conv_finite hb hl x) (conv_finite hb hk x)

theorem conv_shift (F M : Config) (v x : Plane) :
    conv F (fun a => M (a+v)) x = conv F M (x+v) := by
  apply finsum_eq_of_bijective _ (Equiv.addRight v).bijective
  intro a
  change M (a+v)*F (x-a) = M (a+v)*F (x+v-(a+v))
  rw [add_sub_add_right_eq_sub]

theorem conv_one {Ω Λ : Region} (hc : Covers Ω Λ) :
    ∀ᵐ x ∂volume, conv (lamp Ω) (lamp Λ) x = 1 := by
  filter_upwards [hc.2] with x hx
  obtain ⟨a,⟨ha,hy⟩,hu⟩ := hx
  rw [conv,finsum_eq_single _ a,lamp_on ha,lamp_on hy,one_mul]
  intro b hb
  by_cases he : b ∈ Λ
  · rw [lamp_off (show x-b ∉ Ω from fun e => hb (hu b ⟨he,e⟩)),mul_zero]
  · rw [lamp_off he,zero_mul]

theorem support_shift (M : Config) (v : Plane) :
    support (fun a => M (a+v)) = (fun a => a+ -v) '' support M := by
  ext x
  simp only [mem_support,mem_image]
  exact ⟨fun h => ⟨x+v,h,by abel⟩,by rintro ⟨a,ha,rfl⟩; simpa using ha⟩

theorem delta_finite {M : Config} (hl : FLC (support M)) (v : Plane) :
    FLC (support (act (delta v) M)) := by
  apply (hl.add_finite (show ({(0:Plane),-v} : Region).Finite by simp)).mono
  intro x hx
  rw [mem_support,delta_apply] at hx
  by_cases h : M x = 0
  · have h' : M (x+v) ≠ 0 := fun e => hx (by rw [h,e,sub_self])
    exact ⟨x+v,h',-v,by simp,by abel⟩
  · exact ⟨x,h,0,by simp,add_zero x⟩

theorem conv_delta {F M : Config} (hb : Bornology.IsBounded (support F))
    (hl : FLC (support M)) (v x : Plane) :
    conv F (act (delta v) M) x = conv F M x - conv F M (x+v) := by
  have he : act (delta v) M = M - fun a => M (a+v) := funext (delta_apply v M)
  rw [he,conv_sub hb hl.localfinite (by rw [support_shift]; exact (hl.translate _).localfinite),
    conv_shift]

end Shift
end PlanarTiling
