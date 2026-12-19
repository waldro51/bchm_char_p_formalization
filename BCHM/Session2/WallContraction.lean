module

public import BCHM.Session2.WallMargins
import BCHM.Session4.ExPullback
import BCHM.Session1.EffectiveDegree
import BCHM.Session1.ProjectiveAmple
import BCHM.Session3.GStepsExceptional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A Stein factor of the semiample wall contracts one numerical ray.
Its contracted curves lie on the current prime. Smallness follows by
testing a covering curve in any candidate exceptional divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallNumbers
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y : Variety k}
  {m : ℕ} {F : Fan m} {i : Fin m} (A : Test F i X W)
  (g : Modification X Y) (v : Modification Y W) (hy : IsNormal Y.S)
  (he : g.f ≫ v.f = A.π.f) {M : Divisor Y}
  (hm : Ample v.f M) (hp : PullsTo g M A.H)

include he in
theorem vertical {C : Curve X} (hc : C.Vertical g.f) : C.Vertical A.π.f := by
  rw [← he]
  exact fun x y => congrArg v.f (hc x y)

include he hy hm hp in
theorem face {α : CurveClass X} (h : α ∈ Cone g.f) :
    α ∈ Cone A.π.f ∧ α A.H = 0 := by
  have hx := A.dlt.1.2.1.1
  constructor
  · refine closure_mono ?_ h
    rintro β ⟨n,C,r,hC,hr⟩
    exact ⟨n,C,r,fun l => ⟨vertical A g v he (hC l).1,(hC l).2⟩,hr⟩
  · have heq := cone_eq (realCartierOfFactorial A.factorial _) realZero
      (fun C hc => (Session4.degreePullConstant g hy hx C hc (ampleReal hm) hp).trans
        (degree_zero hx C).symm) h
    have hz := cone_linear hx realZero realZero 1 h
    rw [one_smul,add_zero,one_mul] at hz
    exact heq.trans (by linarith)

include he hy hm hp in
theorem signs {C : Curve X} (hc : C.Vertical g.f) :
    0 < degree C A.L ∧ degree C (A.E i.castSucc).divisor < 0 := by
  have hx := A.dlt.1.2.1.1
  obtain ⟨D,hd,_⟩ := effectiveAmple hx g.projective
  have hn : C.cls ≠ 0 := by
    intro e
    have hh := congrFun e D
    simp [Curve.cls,realCartier hd.1] at hh
    exact (ample_degree hx hd hc).ne hh.symm
  obtain ⟨h,h'⟩ := face A g v hy he hm hp (curve_mem hc)
  simpa only [Curve.cls,if_pos (realCartierOfFactorial A.factorial _)] using nullPositive A h h' hn

include he hy hm hp in
theorem positive : Ample g.f A.L ∧ Ample g.f (-(A.E i.castSucc).divisor) := by
  have hx := A.dlt.1.2.1.1
  have hr := realCartierOfFactorial A.factorial
  constructor
  · apply (ampleConeCriterion _ g.projective hx _ (hr _)).mpr
    intro α h hn
    obtain ⟨hh,hw⟩ := face A g v hy he hm hp h
    exact (nullPositive A hh hw hn).1
  · apply (ampleConeCriterion _ g.projective hx _ (hr _)).mpr
    intro α h hn
    obtain ⟨hh,hw⟩ := face A g v hy he hm hp h
    change 0 < functional A hh (-(A.E i.castSucc).divisor)
    rw [map_neg]
    exact neg_pos.mpr (nullPositive A hh hw hn).2

include he hy hm hp in
theorem small : Small g := by
  intro P
  by_contra hh
  by_cases e : P = A.E i.castSucc
  · subst P
    obtain ⟨V,hV,hzero⟩ := A.generic
    obtain ⟨C,hc,_,h⟩ := Graphs.covered_by_curves g hy _ hh (A.π.f ⁻¹ᵁ V) hV
    exact (signs A g v hy he hm hp hc).1.ne'
      (hzero C (vertical A g v he hc) ⟨_,h⟩)
  · let D := A.E i.castSucc
    have hd : P.val ∉ D.locus := by
      intro h
      have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
      have hlt := lt_of_le_not_ge hle (fun hge => e (Subtype.ext
        ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq))
      have := Order.coheight_add_one_le hlt
      rw [P.property,D.property] at this
      norm_num at this
    obtain ⟨C,hc,_,h⟩ := Graphs.covered_by_curves g hy P hh
      ⟨D.locusᶜ,isClosed_closure.isOpen_compl⟩ hd
    have hs : support D.divisor = D.locus := by
      ext x
      simp [support,Prime.divisor,Finsupp.mem_support_iff]
    exact (signs A g v hy he hm hp hc).2.not_ge (effective_degree A.dlt.1.2.1.1 C
      (realCartierOfFactorial A.factorial _) (primeEffective D) (by rw [hs]; exact h))

include he hy hm hp in
theorem rank (C : Curve X) (hc : C.Vertical g.f) : RankOne g.f := by
  have hx := A.dlt.1.2.1.1
  have hr := realCartierOfFactorial A.factorial
  have hl := (signs A g v hy he hm hp hc).1
  refine ⟨A.L,hr _,fun hn => hl.ne' ((degree_eq hx (hr _) realZero hn hc).trans
    (degree_zero hx C)),fun D hd => ?_⟩
  refine ⟨degree C D / degree C A.L,hr _,fun B hb => ?_⟩
  obtain ⟨h₁,h₁'⟩ := face A g v hy he hm hp (curve_mem hb)
  obtain ⟨h₂,h₂'⟩ := face A g v hy he hm hp (curve_mem hc)
  have hh := congrFun (proportional A h₁ h₂ h₁' h₂' (degree B A.L / degree C A.L)
    (by simp [Curve.cls,hr,hl.ne'])) D
  simp only [Pi.smul_apply,smul_eq_mul,Curve.cls,if_pos (hr _)] at hh
  rw [sub_eq_add_neg,← neg_smul,linearDegree hx B _ _ _ hd (hr _),hh]
  ring

end BCHM.Comparison.WallNumbers
end
