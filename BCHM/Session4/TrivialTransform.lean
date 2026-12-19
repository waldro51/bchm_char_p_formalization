module

public import BCHM.Types.Directed
public import BCHM.Session4.ExPullback
public import BCHM.Cone
import all BCHM.Session4.DirMovable
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Geography
open Directed Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem trivialTransform (hx : IsNormal X.S) (hf : QFactorial X)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y) (D : Divisor X) (hz : NumEq π D 0) :
    ∃ G : Divisor φ.Y, TransformsTo φ D G ∧ NumEq φ.ρ G 0 := by
  obtain ⟨G,L,M,h⟩ := comparison_exists (φ := φ) hx hf hy D
  rw [NumEq,sub_zero] at hz
  have hle := comparison_trivial hx hy h hz.1 hz.2
  have hn : Comparison φ ((-1 : ℝ) • D) ((-1 : ℝ) • G) ((-1 : ℝ) • L) ((-1 : ℝ) • M) := by
    refine ⟨?_,pullsSmul _ h.left _,pullsSmul _ h.right _⟩
    intro E P Q hp hq
    rw [Finsupp.smul_apply,Finsupp.smul_apply,h.transform E P Q hp hq]
  have hge := comparison_trivial hx hy hn (realSmul hz.1 _) (fun C hc => by
    rw [degree_smul hx C hz.1,hz.2 C hc,mul_zero])
  rw [neg_one_smul,neg_one_smul,neg_le_neg_iff] at hge
  obtain rfl := le_antisymm hle hge
  have hG := realCartierOfFactorial hy G
  have hL := pull_cartier_real φ.a hx φ.normalW hz.1 h.left
  have hres := restrictsOfPull φ.b φ.normal φ.normalW hG h.right
  refine ⟨G,h.transform,?_⟩
  rw [NumEq,sub_zero]
  refine ⟨hG,fun C hv => ?_⟩
  have hc : C.cls ∈ ConeOn φ.ρ (Set.range φ.b.f) := by
    rw [Set.range_eq_univ.mpr (Resolution.surjective φ.b)]
    exact curve_mem hv
  obtain ⟨β,hβ,hp⟩ := pushClosedCone φ.normal φ.normalW φ.ρ φ.projective
    φ.b.f φ.b.projective C.cls hc
  rw [← φ.overBase] at hβ
  have htriv (R : Curve φ.W) (hr : R.Vertical (φ.a.f ≫ π)) : degree R L = 0 := by
    apply pull_trivial φ.a hx φ.normalW R hz.1 h.left
    intro R' he
    apply hz.2
    intro x y
    obtain ⟨u,hu⟩ := he ▸ Set.mem_range_self (f := R'.f) x
    obtain ⟨v,hv⟩ := he ▸ Set.mem_range_self (f := R'.f) y
    rw [← hu,← hv]
    exact hr u v
  have hzero : β L = 0 := by
    refine closure_minimal ?_ (isClosed_eq (continuous_apply L) continuous_const) hβ
    rintro _ ⟨n,R,r,hR,rfl⟩
    change (∑ i, r i • (R i).cls) L = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [Curve.cls,hL,htriv _ (hR i).1]
  simpa [Curve.cls,hG] using (hp _ _ hres).symm.trans hzero

theorem nefOnSegment (hx : IsNormal X.S) (hf : QFactorial X)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y) (D E : Divisor X)
    (hz : NumEq π D 0) (hn : NefOn φ E) (t : ℝ) (ht : 0 ≤ t) :
    NefOn φ ((1-t) • D + t • E) := by
  obtain ⟨G,hG,hz'⟩ := trivialTransform hx hf φ hy D hz
  rw [NumEq,sub_zero] at hz'
  obtain ⟨F,hF,hn⟩ := hn
  refine ⟨(1-t) • G + t • F,?_,?_⟩
  · intro P Q R hq hr
    simp only [Finsupp.add_apply,Finsupp.smul_apply,hG P Q R hq hr,hF P Q R hq hr]
  · refine (nefCurveCriterion _ φ.projective φ.normal _
      (realAdd (realSmul hz'.1 _) (realSmul hn.1 _))).mpr fun C hv => ?_
    rw [linearDegree φ.normal C _ _ _ (realSmul hz'.1 _) hn.1,
      degree_smul φ.normal C hz'.1,hz'.2 C hv,mul_zero,zero_add]
    exact mul_nonneg ht ((nefCurveCriterion _ φ.projective φ.normal _ hn.1).mp hn C hv)

end BCHM.Geography
end
end
