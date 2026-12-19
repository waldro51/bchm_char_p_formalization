module

public import BCHM.Session4.InductionBound
public import BCHM.NumericalDescent
public import BCHM.Session5.DescentAssembly
public import BCHM.Session5.NullLimit
import BCHM.Session1.BBVeryAmple
import BCHM.Session2.DilutionRegular
import BCHM.Session4.FibreDimensions
import BCHM.Session5.FiniteNull
import BCHM.Session5.PsefCharts
import Mathlib.Tactic.Abel

/-! Numerical descent retaining the absolute correction and a semiample
representative on every trace model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u
namespace BCHM.NV

variable {k : Type u} [Field k] {X Y U W V Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}
attribute [local instance] Variety.scalars

structure FreeLimit {P : LimitProblem π ζ} (S : MovingSequence P) (Q : MapGraph π) where
  W : Variety k
  V : Variety k
  a : Modification W X
  b : Modification V Q.Y
  g : W.S ⟶ V.S
  L : LimitingPart S a
  B : Divisor V
  E : Divisor W
  N : Divisor W
  M : Divisor W
  regW : Regular W
  regV : Regular V
  contraction : Contraction g
  resolves : Resolves Q a (g ≫ b.f)
  eff : 0 ≤ E
  exceptional : ∀ F ∈ E.support, Exceptional a F
  closed : ClosedMovable B
  pull : ProperRestriction g B N
  num : FieldTrivial (L.D - L.limit + M - (N-E))
  correction : NumEq (a.f ≫ π) M 0
  convergence : ∀ F, Tendsto (fun i => L.N i F) atTop (𝓝 (L.limit F))
  trace : ℕ → TraceSystem (absoluteMap W)
  eq : ∀ i, (trace i).T = L.D + S.t i • L.H - L.N i + M
  corrected : ∀ i, IsCorrected S i a M (trace i)

theorem descendFreeLimit [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (hπ : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P)
    (Q : MapGraph π) (hq : NullQuotient S.total Q) :
    Nonempty (FreeLimit S Q) := by
  obtain ⟨W,Z',a,b,f,hw,hz,hf,hres,hd⟩ := resolveQuotient hp hr.inRange P S Q hq
  have hpw : IsHProjective W.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 P.totalProjective
  have hpz := projectiveImage hf.1 hf.2.2.1 hpw
  have hb : ∃ z : Fin (p^0) → k, ∀ t : k, ∃ c : Fin (p^0) → k, t = ∑ i, c i ^ p * z i := by
    rw [pow_zero]
    refine ⟨fun _ => 1,fun t => ?_⟩
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq t hp.pos
    exact ⟨fun _ => x,by simp [hx]⟩
  obtain ⟨D⟩ := prepareDescent hp hb f hf hw hz hpw hpz
  let e := chainMod D.old a
  let d := chainMod D.base b
  have he : Resolves Q e (D.g ≫ d.f) := by
    obtain ⟨R,u,v,hu,hv⟩ := hres
    obtain ⟨T,i,j,_,hij⟩ := commonModel (normalOfRegular hw) D.old u
    refine ⟨T,i,chainMod j v,?_,?_⟩
    · change i.f ≫ D.old.f ≫ a.f = (j.f ≫ v.f) ≫ Q.a.f
      rw [← Category.assoc,hij,Category.assoc,hu,Category.assoc]
    change i.f ≫ D.g ≫ D.base.f ≫ b.f = (j.f ≫ v.f) ≫ Q.b
    rw [← Category.assoc D.g,D.comm,Category.assoc D.old.f,← Category.assoc i.f,
      hij,Category.assoc,hv,Category.assoc]
  obtain ⟨L,M,hm,hc,hcvg,htr⟩ := freeLimit hp hr hπ P S e D.regW
  have ht := trivialCorrection hπ P S Q hq e d D.g D.regW he L hm
  have hn := normalOfRegular D.regW
  obtain ⟨A,hA⟩ := Standard.affineSystemExists hn
  obtain ⟨l,_,hl⟩ := BB.veryAmplePower hn D.projW (H := A) ⟨1,one_pos,by simpa using hA⟩
  obtain ⟨n,hN⟩ := Session4.dimensionNatural W
  obtain ⟨m,hM⟩ := Session4.dimensionNatural Z'
  rw [hN,hM] at hd
  have hmn : m < n := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hd)
  have hdim : topologicalKrullDim W.S = topologicalKrullDim Z'.S + (n-m : ℕ) := by
    rw [hN,hM,← Nat.cast_add,Nat.add_sub_of_le hmn.le]
  obtain ⟨B,E,N,hB,_,hN',ht',hE,hF⟩ := descendProperAverage D hw (n-m)
    (Nat.sub_pos_of_lt hmn) hdim _ _ hc ht hl
  choose T hT hcorrect using htr
  exact ⟨⟨D.W,D.V,e,d,D.g,L,B,E,N,M,D.regW,D.regV,D.contraction,he,hE,
    fun F hF' h => (hF F hF').1 (Resolution.coheight_one a P.normal _ h),hB,hN',ht',
    hm,hcvg,T,hT,hcorrect⟩⟩

end BCHM.NV
end
