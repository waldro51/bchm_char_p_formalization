module

public import BCHM.Session5.WitnessNef
public import BCHM.Session5.WitnessResolution
public import BCHM.Session5.WitnessModel
public import BCHM.Session5.MovPositive
import BCHM.Session5.MovCost
import BCHM.Session5.MovPoint
import BCHM.Session5.MovProbe
import BCHM.Session1.BBPointModel

/-! Fix the finite polarization combination before choosing either point.
The two point modifications then enter the same simultaneous resolution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.FreeLimit.Series
open MovingPlace
variable {k : Type u} [Field k] {X U Z : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} {D : FreeLimit S Q}
  (J : D.Series) (M : ∀ j, J.Model j)

def Suitable {s : ℕ} (i : Fin s → ℕ) (m : Fin s → ℚ) (c : ℝ) (v : D.V.S) : Prop :=
  (∀ j, IsoAt (J.part j).a.f v) ∧
  ∀ C : Curve D.V, C.Vertical D.base → Meets C v →
    ∀ r : ℕ, pointOrder C v r → ∃ e : Fin s → ℝ,
      (∀ j, GraphDegree (polar (M (i j))) C (e j)) ∧ 2*c*r < ∑ j, (m j : ℝ) * e j

variable [IsAlgClosed k]

theorem select [Uncountable k] (hq : NullQuotient S.total Q)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ (s : ℕ) (i : Fin s → ℕ) (m : Fin s → ℚ), (∀ j, 0 < m j) ∧
      (∑ j, (m j : ℝ) * J.t (i j)) < ε ∧ VeryGeneral D.V (J.Suitable M i m c) := by
  obtain ⟨s,i,m,hm,he,h⟩ := MovingJet.smallCost D.projectiveBase (normalOfRegular D.regV)
    J.H J.ampleH (fun j => polar (M j)) J.t J.tends J.pos J.rat (J.dominantCost M)
    (J.positive M hq) (2*c) ε (mul_pos two_pos hc) hε
  have hi (j : ℕ) : VeryGeneral D.V (IsoAt (J.part j).a.f) := by
    obtain ⟨O,ho,hi⟩ := Resolution.iso_generic (J.part j).a
    exact (VeryGeneral.ofOpen O ⟨_,ho⟩).imp fun _ hx => ⟨O,hx,hi⟩
  exact ⟨s,i,m,hm,he,(VeryGeneral.forallNat _ hi).inter h⟩

set_option maxHeartbeats 1000000 in
theorem resolvePair {p : ℕ} [CharP k p] (hp : p.Prime) (a : ℕ)
    {s : ℕ} (i : Fin s → ℕ) (m : Fin s → ℚ) (c : ℝ) (B : Divisor D.W)
    (v w : D.V.S) (hv : IsClosed ({v} : Set D.V.S)) (hw : IsClosed ({w} : Set D.V.S))
    (hne : genericPoint D.V.S ≠ v) (hne' : genericPoint D.V.S ≠ w)
    (hsv : J.Suitable M i m c v) (hsw : J.Suitable M i m c w) :
    ∃ (Y : Variety k) (b : Modification Y D.W) (u : Modification Y (S.T a).φ.W)
      (r : ∀ l, Y.S ⟶ (J.part (i l)).Y.S) (F G : Divisor Y) (A : Closeds Y.S),
      IsNormal Y.S ∧ Regular Y ∧ b.f ≫ D.a.f = u.f ≫ (S.T a).φ.a.f ∧
      (∀ l, r l ≫ (J.part (i l)).a.f = b.f ≫ D.g) ∧
      (∀ l, Function.Surjective (r l)) ∧
      FibreEquations (b.f ≫ D.g) v F ∧ FibreEquations (b.f ≫ D.g) w G ∧
      J.ExceptionalData M i m c (b.f ≫ D.g) v F ∧ J.ExceptionalData M i m c (b.f ≫ D.g) w G ∧
      (∀ E : Prime Y, b.f E.val ∈ support B → E.val ∈ A) ∧
      (∀ y, ¬IsoAt b.f (b.f y) → y ∈ A) ∧ ∀ y, StrictAt Y.S A y := by
  obtain ⟨V,v',E,hnv,hE,_,ha,he⟩ := BB.pointModel (X := D.V) v hv hne
  obtain ⟨W,w',H,hnw,hH,_,ha',hh⟩ := BB.pointModel (X := D.V) w hw hne'
  obtain ⟨Y,b,u,r,p,q,A,hy,hreg,hb,hr,hs,hp,hp',hq,hq',hA,hbad,hstrict⟩ :=
    J.resolve hp a i v' w' B
  obtain ⟨F,hF,hF'⟩ := fibrePull v' hnv he hE p hp'
  obtain ⟨G,hG,hG'⟩ := fibrePull w' hnw hh hH q hq'
  rw [hp] at hF'
  rw [hq] at hG'
  exact ⟨Y,b,u,r,F,G,A,hy,hreg,hb,hr,hs,hF',hG',
    ⟨hv,hsv.1,hsv.2,V,v',E,p,hnv,hE,ha,he,hp,hF⟩,
    ⟨hw,hsw.1,hsw.2,W,w',H,q,hnw,hH,ha',hh,hq,hG⟩,hA,hbad,hstrict⟩

end BCHM.NV.FreeLimit.Series
end
