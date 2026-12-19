module

public import BCHM.Session3.GraphTerminal
public import BCHM.Session3.GraphScaling
public import BCHM.Session3.GStepsSupportRay
import BCHM.Session3.GStepsUpper
import BCHM.Session3.SpreadRank
import BCHM.Session4.ExPullback
import BCHM.GraphsSteps
import Mathlib.Tactic.Linarith

/-! The invariants needed both over the graph and over the original base.
The polarization has an effective representative supported on the floor
and a second representative with a reserved fractional part. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4
variable {k : Type u} [Field k] {X Z W V : Variety k} {a : Modification X W}
  {K B C H : Divisor X} {L : Divisor W}

structure GraphTrace (a : Modification X W) (K B C H : Divisor X) (L : Divisor W) : Prop where
  adjoint : ∃ E, GraphAdjoint a K B E
  push : PushesTo a H L
  equiv : QPrincipal (C-H)
  effective : 0 ≤ H
  floors : ∀ P, H P ≠ 0 → B P = 1
  rat : RationalDiv B
  scaling : RationalDiv C

theorem GraphTrace.transform [IsAlgClosed k] {π : X.S ⟶ V.S} (φ : BirationalContraction π)
    (g : GraphTrace a K B C H L)
    (hx : IsNormal X.S) (b : Modification φ.Y W) (he : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    {K' B' C' H' : Divisor φ.Y} (hk : TransformsTo φ K K')
    (hb : TransformsTo φ B B') (hc : TransformsTo φ C C') (hh : TransformsTo φ H H') :
    GraphTrace b K' B' C' H' L := by
  obtain ⟨E,hE⟩ := g.adjoint
  obtain ⟨F,hF,_⟩ := transformUnique hx φ E
  have lift (Q : Prime φ.Y) : ∃ P : Prime X, H' Q = H P ∧ B' Q = B P ∧ C' Q = C P := by
    obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (by rw [hJ];exact Q.property)⟩
    exact ⟨P,hh J P Q rfl hJ,hb J P Q rfl hJ,hc J P Q rfl hJ⟩
  refine ⟨⟨F,GraphAdjoint.transform φ hE hx b he hk hb hF⟩,
    graph_transform_push φ a b he hh g.push,?_,fun Q => ?_,fun Q hQ => ?_,
    fun Q => ?_,fun Q => ?_⟩
  · exact qprincipal_transform φ hx g.equiv fun J P Q hp hq =>
      congrArg₂ (· - ·) (hc J P Q hp hq) (hh J P Q hp hq)
  · obtain ⟨P,hP,_⟩ := lift Q
    exact (g.effective P).trans_eq hP.symm
  · obtain ⟨P,hP,he,_⟩ := lift Q
    exact he.trans (g.floors P (hP ▸ hQ))
  · obtain ⟨P,_,he,_⟩ := lift Q
    rw [he]
    exact g.rat P
  · obtain ⟨P,_,_,he⟩ := lift Q
    rw [he]
    exact g.scaling P

variable [IsAlgClosed k]

theorem GraphTrace.upper (len : LengthOn X)
    (g : GraphTrace a K B C H L) (n : ℕ) (hn : topologicalKrullDim X.S = n)
    (hf : QFactorial X) (h : Dlt K B) (d : Modification X Z) (b : Modification Z W)
    (he : d.f ≫ b.f = a.f) (hz : IsNormal Z.S)
    {A : Divisor Z} (ha : AmpleCartier b.f A) (hh : PullsTo d A H)
    (hnef : Nef d.f (K+B)) (v : ℝ) (hv : 2*((n:ℝ)-1) ≤ v) :
    Nef a.f (K+B+v • C) := by
  have hx := h.1.2.1.1
  have hr := restrict_basis_pull d hx hz ha.1 hh
  obtain ⟨E,hE⟩ := g.adjoint
  have hF := hE.form hx hf (d.f ≫ b.f)
  have hu := graphUpperOfLength len n hn hf d b K B H h hz hnef hr.2.1 A ha hr
    (fun _ hα => hF.negative hx hf hα.1)
  have rc := realCartierOfFactorial hf
  have hnum := num_of_qprincipal hx hf a.f _ _ g.equiv
  apply (nefCurveCriterion _ a.projective hx _ (rc _)).mpr
  intro T ht
  have ht' : T.Vertical (d.f ≫ b.f) := he.symm ▸ ht
  have hle : 0 ≤ degree T H := by
    rcases graphDegree d b hx hz ha hr T ht' with ⟨_,h0⟩ | hp'
    · exact h0.ge
    · exact zero_le_one.trans hp'
  rw [he] at hu
  have hh' := (nefCurveCriterion _ a.projective hx _ (rc _)).mp hu T ht
  rw [linearDegree hx T _ _ _ (rc _) (rc _)] at hh'
  rw [linearDegree hx T _ _ _ (rc _) (rc _),degree_eq hx (rc _) (rc _) hnum ht]
  exact hh'.trans (add_le_add_right (mul_le_mul_of_nonneg_right hv hle) _)

end BCHM.Graphs
end
