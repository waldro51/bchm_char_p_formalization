module

public import BCHM.Session5.MovCompareLate
import BCHM.Foundations
import BCHM.Session5.MovCovers
import BCHM.Session5.MovNef
import Mathlib.Tactic.Linarith

/-! Compare on a finite cover. The two curve lifts through the open
charts are unique, so the initial degree comes from the parameter curve
itself and both sides acquire the same positive factor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {t s m η : ℝ} {T : PositivePart P t} {S : PositivePart P s}
    {G G' : Polarized ζ} {z : Z.S} {y : S.C.S}
    {J : Marked S m η y} {A : Extraction J.v} {R : Tilt J A}

lemma Chart.post (D : Chart T G z) : D.q ≫ T.b = G.a.f ≫ ζ := by
  rw [Chart.q,Category.assoc,D.dst,D.eqb,G.compatible]

lemma Chart.same (D : Chart T G z) (f g : W.S ⟶ G.W.S)
    (h : f ≫ D.q = g ≫ D.q) {x : W.S} (hx : g x = D.w) : f = g := by
  have := D.iso'
  refine (agree D.b D.V g f ?_ (x := x) (by rw [hx]; exact D.mem')).symm
  apply (cancel_mono D.u.hom).mp
  rw [Category.assoc,Category.assoc]
  exact h.symm

lemma Chart.sameSource (D : Chart T G z) (f g : W.S ⟶ G.W.S)
    (h : f ≫ G.a.f = g ≫ G.a.f) {x : W.S} (hx : g x = D.w) : f = g := by
  have := D.iso
  exact (agree G.a D.O g f h.symm (x := x) (by rw [hx]; exact D.mem)).symm

lemma Chart.expensive (D : Chart T G z) {c : ℝ} (hc : 0 ≤ c)
    (hbound : BoundAt T.b T.L D.y c)
    (C : Curve W) (f : C.T.S ⟶ G.W.S) (hk : f ≫ G.W.toSpec = C.T.toSpec)
    (hn : ∃ x y, D.q (f x) ≠ D.q (f y)) (x : C.T.S) (hx : f x = D.w)
    (hv : ∀ x y, T.b (D.q (f x)) = T.b (D.q (f y))) :
    c < mapDeg C (f ≫ D.q) T.L := by
  let E : Curve T.C := { C with
    f := f ≫ D.q
    overK := by rw [Category.assoc,D.qk,hk]
    nonconstant := hn }
  have hhit : Meets E D.y := ⟨x,congrArg D.q hx⟩
  obtain ⟨n,hn⟩ := orderExists E D.closed
  have hn' := orderPos E D.closed hhit hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  exact (le_mul_of_one_le_right hc h₁).trans_lt (hbound E hv hhit n hn)

namespace Diagram
variable {D : Chart T G z} {N : Chart S G' z} {v : Place T.φ.Y}
    {M : Late R} (B : Diagram D N v M)

set_option maxHeartbeats 1600000 in
include B in
theorem cost (h : s < t) {c : ℝ} (hc : 0 ≤ c) (hbound : BoundAt T.b T.L D.y c)
    (C : Curve M.φ.Y) (hv : C.Vertical (M.φ.ρ ≫ S.b))
    (h₁ : ∃ x, M.φ.ρ (C.f x) = y) (h₂ : 0 < degree C M.L) :
    c < degree C M.L + (t-s)*degree C M.H := by
  obtain ⟨x,hx⟩ := h₁
  have hn : ∃ a b, (C.f ≫ M.φ.ρ) a ≠ (C.f ≫ M.φ.ρ) b := by
    by_contra! h
    have he := mapDegRestriction M.φ.normal M.φ.normal S.stein.2.1 C C.overK
      M.φ.projective.2 M.pulls
    rw [mapDegVertical M.φ.normal C h (ampleReal S.ample)] at he
    exact h₂.ne' he
  obtain ⟨u,hu,hux,hu',huk⟩ := N.targetLift C (C.f ≫ M.φ.ρ)
    (by rw [Category.assoc,M.φ.projective.2,C.overK]) hn x (hx.trans B.ys)
  obtain ⟨w,hw,hwx,hw',hwk⟩ := D.sourceLift C (u ≫ G'.a.f)
    (by rw [Category.assoc,G'.a.projective.2,huk]) hu' x
    (by rw [Scheme.Hom.comp_apply,hux,N.src])
  have hW : (w ≫ D.q) ≫ T.C.toSpec = C.T.toSpec := by rw [Category.assoc,D.qk,hwk]
  have he : (w ≫ D.q) ≫ T.b = C.f ≫ M.φ.ρ ≫ S.b := by
    rw [Category.assoc,D.post,← Category.assoc,hw,Category.assoc,← N.post,← Category.assoc,
      hu,Category.assoc]
  have hold := D.expensive hc hbound C w hwk hw' x hwx (by
    intro a b
    change ((w ≫ D.q) ≫ T.b) a = ((w ≫ D.q) ≫ T.b) b
    rw [he]
    exact hv a b)
  obtain ⟨V,g,hg,hs,hgc,_⟩ := Foundations.liftCurve _ B.target.f B.target.projective
    (Resolution.surjective B.target) C hv
  obtain ⟨j,hj⟩ := hs x
  have he' : V.f ≫ B.l' = g ≫ u :=
    N.same _ _ (by rw [Category.assoc,B.endLift,← Category.assoc,← hgc,Category.assoc,
      ← hu,Category.assoc]) (x := j) (by rw [Scheme.Hom.comp_apply,hj,hux])
  have hz : V.f ≫ B.base = g ≫ u ≫ G'.a.f := by
    rw [base,← B.second,← Category.assoc,he',Category.assoc]
  have hV : V.f ≫ B.l = g ≫ w :=
    D.sameSource _ _ (by rw [Category.assoc,B.first,Category.assoc,hw];exact hz)
      (x := j) (by rw [Scheme.Hom.comp_apply,hj,hwx])
  have hcomp := B.compare h V j (by
    rw [← Scheme.Hom.comp_apply,hz,Scheme.Hom.comp_apply,hj,Scheme.Hom.comp_apply,hux,N.src])
  rw [← B.start,← Category.assoc,hV,Category.assoc,← hgc] at hcomp
  have hgk : g ≫ C.T.toSpec = V.T.toSpec := by
    rw [← C.overK,← Category.assoc,hgc,Category.assoc,B.target.projective.2,V.overK]
  obtain ⟨d,e,hd,hde,hr⟩ := coverDegree g hs
  rw [mapDegCover B.r.normal M.φ.normal T.stein.2.1 V C hW hgk hs d e hde hr
      (ampleReal T.ample),mapDegCover B.r.normal M.φ.normal M.φ.normal V C C.overK hgk hs d e
      hde hr (realCartierOfFactorial M.qfact _)] at hcomp
  have hupp := le_of_mul_le_mul_left hcomp (Nat.cast_pos.mpr hd)
  rw [mapDegLinear M.φ.normal M.φ.normal C C.overK M.nefL.1
    (realCartierOfFactorial M.qfact _) (t-s)] at hupp
  exact hold.trans_le hupp

end Diagram
end BCHM.NV.MovingPlace
end
