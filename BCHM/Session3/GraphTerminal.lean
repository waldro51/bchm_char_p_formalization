module
public import BCHM.Session3.GraphAdjoint
public import BCHM.Session3.GraphSmall
import BCHM.GraphsSteps
import BCHM.Numerical
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

/-! A nef endpoint of the second program gives the forbidden flip. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z W : Variety k}
  {K B : Divisor X} {S : Prime X}

theorem graph_transform_push {π : Y.S ⟶ Z.S} (φ : BirationalContraction π)
    (a : Modification Y W) (b : Modification φ.Y W)
    (he : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    {D : Divisor Y} {D' : Divisor φ.Y} {L : Divisor W}
    (ht : TransformsTo φ D D') (hp : PushesTo a D L) : PushesTo b D' L := by
  intro P Q hq
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  let R : Prime Y := ⟨φ.a.f E.val,φ.noExtraction E (by rw [hE];exact Q.property)⟩
  refine (ht E R Q rfl hE).trans (hp P R ?_)
  change (φ.a.f ≫ a.f) E.val = P.val
  rw [he,Scheme.Hom.comp_apply,hE,hq]

theorem graph_terminal (a : Modification X W) (ha : NegativeFloor a K S B)
    (b : Modification Y W) (hy : IsNormal Y.S) (hf : QFactorial Y)
    {M G E H C : Divisor Y} (h : GraphAdjoint b M G E)
    {L : Divisor W} {m v : ℝ} (hm : 0 < m)
    (hp : PushesTo a (m • S.divisor) L) (hp' : PushesTo b H L)
    (hc : QPrincipal (C-H)) (hv : 0 < v) (hu : Nef b.f (M+G+v • C))
    (hn : Nef b.f (M+G)) : FlipExists a K (S.divisor+B) := by
  have hw := ha.2.2.2.2.2.2.1.2.1
  have rc := realCartierOfFactorial hf
  have he := num_of_qprincipal hy hf b.f (M+G) E h.principal
  have he' : Nef b.f E := by
    apply (nefCurveCriterion _ b.projective hy _ (rc _)).mpr
    intro T ht
    rw [← degree_eq hy (rc _) (rc _) he ht]
    exact (nefCurveCriterion _ b.projective hy _ (rc _)).mp hn T ht
  obtain ⟨hz,hs⟩ := smallEndpoint b hy hw E he' h.effective h.positive
  apply flip_of_nef_polarization a ha b hy hf hs hm hp hp'
  apply (nefCurveCriterion _ b.projective hy _ (rc _)).mpr
  intro T ht
  have htt := (nefCurveCriterion _ b.projective hy _ (rc _)).mp hu T ht
  rw [linearDegree hy T _ _ v (rc _) (rc _),degree_eq hy (rc _) (rc _) he ht,hz,
    degreeZero hy T,zero_add,degree_eq hy (rc _) (rc _)
      (num_of_qprincipal hy hf b.f C H hc) ht] at htt
  exact nonneg_of_mul_nonneg_right htt hv

end BCHM.Graphs
end
