module

public import BCHM.Session5.MovCompareOpen
import BCHM.Session5.DesModels
import BCHM.Session5.DesRestriction
import BCHM.Session5.MovCut
import Mathlib.Tactic.Linarith

/-! Evaluating the corrected and the descended graphs on curves
with their original parametrizations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1 MovingJet
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Z V : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

omit [IsAlgClosed k] in
lemma pulledReal {Y : Variety k} (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {A : Divisor X} {B : Divisor Y}
    (ha : RCartier A) (hb : PullsTo a A B) : RCartier B := by
  obtain ⟨U,hU,hc,-⟩ := pullbackExists hx hy a A ha
  exact (equalPulls hx hy ha hU hb) ▸ hc

lemma correctedDegree (i : ℕ) (A : Curve D.W)
    (hv : A.Vertical (D.a.f ≫ π)) (hn : ∃ u v, (A.f ≫ D.a.f) u ≠ (A.f ≫ D.a.f) v)
    (f : A.T.S ⟶ (D.trace i).Y.S) (hf : f ≫ (D.trace i).a.f = A.f)
    {d : ℝ} (hd : GraphDegree (S.total i) (postCurve D.a A hn) d) :
    mapDeg A f (D.trace i).P = d := by
  have hw := normalOfRegular D.regW
  have hM : NumEq (D.a.f ≫ π) D.M 0 := D.correction
  rw [NumEq,sub_zero] at hM
  obtain ⟨c,N,G,he,hp,hN,hG⟩ := D.corrected i
  let T := D.trace i
  let b := chainMod c (S.T i).φ.b
  have hN' := pulledReal T.a hw T.normal hM.1 hN
  have hG' := pulledReal b (S.T i).φ.normal T.normal (S.T i).neg.1.1 hG
  have hk : f ≫ T.Y.toSpec = A.T.toSpec := by
    rw [← T.a.projective.2,← Category.assoc,hf,A.overK]
  have h₁ : mapDeg A f N = 0 := by
    rw [mapDegPull hw T.normal hw A hk hM.1 hN,hf]
    exact hM.2 A hv
  have h₂ : mapDeg A f G = d := by
    rw [mapDegPull hw T.normal (S.T i).φ.normal A hk (S.T i).neg.1.1 hG]
    change mapDeg A (f ≫ c.f ≫ (S.T i).φ.b.f) _ = d
    rw [← Category.assoc]
    exact evalTotal S i _ hd (f ≫ c.f) (by rw [Category.assoc,← he,← Category.assoc,hf])
  rw [hp,show G + N = G + (1:ℝ) • N by rw [one_smul],
    mapDegLinear hw T.normal A hk hG' hN',h₁,h₂,mul_zero,add_zero]

namespace Series
variable {D} (J : D.Series)

omit [IsAlgClosed k] in
lemma baseProjective (D : FreeLimit S Q) : ProjectiveOver D.base :=
  ⟨IsProjectiveMorphism.comp D.b.projective.1 Q.projective.1,
    by rw [base,Category.assoc,Q.projective.2,D.b.projective.2]⟩

omit [IsAlgClosed k] in
lemma partReal {j : ℕ} (M : J.Model j) : RCartier ((J.part j).Q + J.t j • M.H) := by
  obtain ⟨n,c,A,B,h,h₁,h₂⟩ := M.free
  exact ⟨n,c,B,fun i => (h i).2.1,h₂⟩

lemma partDegree {j : ℕ} (M : J.Model j) (C : Curve D.V)
    (u : C.T.S ⟶ (J.part j).Y.S) (hu : u ≫ (J.part j).a.f = C.f)
    {e : ℝ} (hd : GraphDegree (polar M) C e) :
    mapDeg C u ((J.part j).Q + J.t j • M.H) = e := by
  obtain ⟨l,hl,B,hB,rfl⟩ := hd
  have hu' : Lifts (polar M).toMapGraph C u := ⟨hu,hl.2⟩
  rw [hl.unique hu'] at hB
  have hk : u ≫ (J.part j).Y.toSpec = C.T.toSpec := by
    rw [← (J.part j).a.projective.2,← Category.assoc,hu,C.overK]
  have hm : M.b ≫ M.Y.toSpec = (J.part j).Y.toSpec := bOverK (baseProjective D) (polar M)
  have hn := normalOfRegular D.regV
  rw [mapDegRestriction hn (J.part j).normal M.normal C hk hm M.free]
  exact mapDegEval hn M.normal C (by rw [Category.assoc,hm,hk]) hB

end Series
end BCHM.NV.FreeLimit
end
