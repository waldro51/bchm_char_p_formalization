module

public import BCHM.Session5.WitnessCalculation
public import BCHM.Session5.WitnessSelection
public import BCHM.Session5.MovProbe
import BCHM.Session5.WitnessError
import BCHM.Session5.WitnessParts
import BCHM.Session5.WitnessTransfer
import BCHM.Session5.WitnessNef
import BCHM.Session5.WitnessModel
import Mathlib.Tactic.Positivity

/-! A single dense open of the later model works for all the pairs.
The upper bound applies everywhere and the lower bound applies on that open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1
variable {k : Type u} [Field k] {X U Z V Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

open MovingPlace

structure PairBoundary (a : ℕ) (O : (S.T a).φ.Y.S.Opens) (K : Divisor (S.T a).φ.Y)
    (c : ℝ) (v w : D.V.S) where
  Y : Variety k
  b : Modification Y D.W
  u : Modification Y (S.T a).φ.W
  normal : IsNormal Y.S
  compat : b.f ≫ D.a.f = u.f ≫ (S.T a).φ.a.f
  F : Divisor Y
  G : Divisor Y
  atV : FibreEquations (b.f ≫ D.g) v F
  atW : FibreEquations (b.f ≫ D.g) w G
  B : Divisor (S.T a).φ.Y
  L : Divisor Y
  Δ : Divisor Y
  Ψ : Divisor Y
  M : Divisor Y
  eff : 0 ≤ B
  cartier : RCartier B
  can : IsCanonical L
  push : PushesTo (chainMod u (S.T a).φ.b) L K
  adj : PullsTo (chainMod u (S.T a).φ.b) (K+B) (L+Δ)
  sub : SubPair L Ψ
  klt : Klt L Ψ
  upper : Δ ≤ Ψ + c • (F+G)
  pull : PullsTo (chainMod u (S.T a).φ.b) B M
  lower : ∀ E : Prime Y, (chainMod u (S.T a).φ.b).f E.val ∈ O → c * (F+G) E ≤ M E

variable {D} {J : D.Series}
namespace Series.Allowance

set_option maxHeartbeats 2200000 in
theorem boundary [IsAlgClosed k] {p : ℕ} [CharP k p]
    (R : J.Allowance) (M : ∀ j, J.Model j) (hp : p.Prime)
    {s : ℕ} (i : Fin s → ℕ) (m : Fin s → ℚ) (hm : ∀ j, 0 < m j)
    (hcost : (∑ j, (m j : ℝ) * J.t (i j)) < R.ε)
    (c : ℝ) (hc : 0 < c) (a : ℕ) (hlate : ∀ j, J.index (i j) ≤ a) :
    ∃ (O : (S.T a).φ.Y.S.Opens) (K : Divisor (S.T a).φ.Y),
      (O : Set (S.T a).φ.Y.S).Nonempty ∧ KltPair K 0 ∧
      ∀ v w : D.V.S, IsClosed ({v} : Set D.V.S) → IsClosed ({w} : Set D.V.S) →
        genericPoint D.V.S ≠ v → genericPoint D.V.S ≠ w →
        J.Suitable M i m c v → J.Suitable M i m c w →
        Nonempty (D.PairBoundary a O K c v w) := by
  have hm' (j) : 0 < (m j : ℝ) := Rat.cast_pos.mpr (hm j)
  obtain ⟨T,N,η,hT,hN,hη,hk,hlin⟩ := R.pay i (fun j => (m j : ℝ)) hm' hcost
  obtain ⟨O,K,⟨o⟩,hK,htr⟩ := D.transfer a R.B R.I R.α R.reserve
  refine ⟨O,K,⟨o.val,o.property⟩,hK,fun v w hv hw hne hne' hsv hsw => ?_⟩
  obtain ⟨Y,b,u,r,F,G,Z',hy,_,hbu,hr,hs,hF,hG,hv',hw',hz,hx,hstrict⟩ :=
    J.resolvePair M hp a i m c (R.residual N) v w hv hw hne hne' hsv hsw
  choose A B hA hB hb hAB using fun j => J.split M b hy (r j) (hr j) (hs j) (hT j)
  obtain ⟨U',A',hU,hu,ha,ha'⟩ := D.lateDifference a b u hy hbu
  have hπ : (b.f ≫ D.g) ≫ D.base = b.f ≫ D.a.f ≫ π := by rw [Category.assoc,D.comm]
  have hproj : ProjectiveOver ((b.f ≫ D.g) ≫ D.base) := by
    rw [hπ]
    exact ⟨IsProjectiveMorphism.comp b.projective.1 D.totalProj.1,
      by rw [Category.assoc,D.totalProj.2,b.projective.2]⟩
  have hnef := J.nef M i m hm hc _ hy hproj r hr hs A hA hv' hw'
  rw [hπ] at hnef
  have hfg := smul_nonneg hc.le (add_nonneg (fibreSupport hF).1 (fibreSupport hG).1)
  obtain ⟨L,Γ,H,E,W,Δ,Ψ,hl,hp',hΓ,hh,he,hW,hΔ,hd,hΨ,hklt,hle⟩ :=
    R.certify hp i (fun j => (m j : ℝ)) hm' hcost T N η hN hη hk hlin b hy Z' hz hx
      hstrict A B hb hAB _ hfg hnef U' A' hu ha' (fun _ _ hl hg j =>
        J.error (hlate j) b u (r j) hy hbu (hr j) R.pullG hl (hB j) hU ha hg)
  let x := chainMod b D.a
  let y := chainMod u (S.T a).φ.b
  obtain ⟨B',heff,hcart,hpush,hpull,hbound⟩ := htr Y b u x y hy rfl hbu.symm rfl
    (∑ j, (m j : ℝ)) U' A' E L Γ H W Δ hU ha he hp' hΓ hh (hfg.trans hW) hΔ hd
  obtain ⟨D',hD',_,_⟩ := pullbackExists (S.T a).φ.normal hy y _ hcart
  exact ⟨⟨Y,b,u,hy,hbu,F,G,hF,hG,B',L,Δ,Ψ,D',heff,hcart,hl,hpush,hpull,hΨ,hklt,hle,
    hD',fun Q hQ => (hW Q).trans (hbound _ hD' Q hQ)⟩⟩

end Series.Allowance

end BCHM.NV.FreeLimit
end
