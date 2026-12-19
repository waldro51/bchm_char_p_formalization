module

public import BCHM.Session5.MovFixedOrder
public import BCHM.Session5.MovValue
public import BCHM.Moving
import BCHM.Session5.DropClasses
import BCHM.Session5.MovCovers
import BCHM.Session5.MovRayCost
import Mathlib.Tactic.Linarith

/-! Uniformity follows by using the ramification estimate of the first
chosen late model and the intersection estimate of an arbitrary one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {t s m η a : ℝ} {T : PositivePart P t} {S : PositivePart P s}
    {G G' : Polarized ζ} {z : Z.S}

structure Fitted (D : Chart T G z) (v : Place T.φ.Y) (m η a : ℝ)
    (S : PositivePart P s) (G' : Polarized ζ) where
  N : Chart S G' z
  J : Marked S m η N.y
  A : Extraction J.v
  R : Tilt J A
  M : Late R
  B : Diagram D N v M
  bound : ∀ C : Curve M.φ.Y, C.Vertical (M.φ.ρ ≫ S.b) →
    degree C M.F.divisor ≤ a * degree C M.L

namespace Fitted
variable {D : Chart T G z} {v : Place T.φ.Y}
    (Q : Fitted D v m η a S G')

lemma evaluate (b : Modification W Q.B.r.W) (hw : IsNormal W.S)
    (C : Curve W) (V : Curve Z) (g : C.T.S ⟶ V.T.S)
    (hs : Function.Surjective g) (he : g ≫ V.f = C.f ≫ b.f ≫ Q.B.base)
    (d : ℕ) (i : V.T.F →+* C.T.F)
    (hi : C.T.S.fromSpecStalk (genericPoint C.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom i) ≫ V.T.S.fromSpecStalk (genericPoint V.T.S))
    (hd : letI := i.toAlgebra; Module.finrank V.T.F C.T.F = d)
    (hv : V.Vertical ζ) (hm : Meets V z) {l : ℝ} (hl : GraphDegree G' V l)
    {F : Divisor W} (hF : PullsTo (chainMod b Q.B.target) Q.M.F.divisor F) :
    degree C F ≤ a * (d*l) := by
  let q := chainMod b Q.B.target
  obtain ⟨x,y,hxy⟩ := Q.B.destination b C V g hs he hm
  let E : Curve Q.M.φ.Y := { C with
    f := C.f ≫ q.f
    nonconstant := ⟨x,y,fun e => hxy (congrArg Q.M.φ.ρ e)⟩
    overK := by rw [Category.assoc,q.projective.2,C.overK] }
  have hcomp : E.f ≫ Q.M.φ.ρ ≫ S.b = g ≫ V.f ≫ ζ := by
    change (C.f ≫ b.f ≫ Q.B.target.f) ≫ Q.M.φ.ρ ≫ S.b = _
    rw [Category.assoc,Category.assoc,Q.B.comm,Q.B.startOver,
      ← Category.assoc g,he]
    simp only [Diagram.base,Category.assoc]
  have hv' : E.Vertical (Q.M.φ.ρ ≫ S.b) := by
    intro x y
    change (E.f ≫ Q.M.φ.ρ ≫ S.b) x = (E.f ≫ Q.M.φ.ρ ≫ S.b) y
    rw [hcomp]
    exact hv (g x) (g y)
  have h₁ : degree C F = degree E Q.M.F.divisor :=
    mapDegPull hw hw Q.M.φ.normal C C.overK (realCartierOfFactorial Q.M.qfact _) hF
  have h₂ : degree E Q.M.L = d*l := Q.B.degreeOnCover b hw C V g hs he d i hi hd hm hl
  rw [h₁,← h₂]
  exact Q.bound E hv'

set_option maxHeartbeats 1500000 in
include Q in
theorem positive (hz : IsClosed ({z} : Set Z.S)) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s' : ℝ} {S' : PositivePart P s'} {G'' : Polarized ζ},
      Fitted D v m η a S' G'' → UniformSlope G'' z c := by
  obtain ⟨e,he,hbound⟩ := Q.B.orderBound hz
  have he' : (0:ℝ) < e := Nat.cast_pos.mpr he
  have hp := mul_pos he' ha
  refine ⟨(1/2)/(e*a),div_pos (by norm_num) hp,?_⟩
  intro s' S' G'' Q' V hv hm n hn l hl
  obtain ⟨W,b,b',hw,h⟩ := commonModel T.φ.normal Q.B.r.c Q'.B.r.c
  obtain ⟨F,hF,hb,hb'⟩ := Q.B.sameMarked Q'.B b b' hw h Q.N.closed Q'.N.closed
  obtain ⟨C,g,hg,hs,hg',_⟩ := Foundations.liftCurve ζ (b.f ≫ Q.B.base)
    (projectiveCompose b.projective Q.B.baseProjective)
    (Q.B.baseSurjective.comp (Resolution.surjective b)) V hv
  obtain ⟨d,i,hd,hi,hr⟩ := coverDegree g hs
  have h₀ := hbound W b hw F hb C V g hs hg' d i hi hr hm n hn
  rw [Q.B.commonBase Q'.B b b' h] at hg'
  have h₁ := Q'.evaluate b' hw C V g hs hg' d i hi hr hv hm hl hb'
  have h₂ : (n:ℝ) ≤ l * (e*a) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd)
    exact (h₀.trans (mul_le_mul_of_nonneg_left h₁ he'.le)).trans_eq (by ring)
  have h₃ : (0:ℝ) < n := Nat.cast_pos.mpr (orderPos V hz hm hn)
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  linarith

end Fitted
end BCHM.NV.MovingPlace
end
