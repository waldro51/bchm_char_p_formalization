module

public import BCHM.Session5.WitnessDirections
import BCHM.Session5.PayForError
import BCHM.Session5.Reserve
import BCHM.Session5.BigBase
import BCHM.Session5.DropBound
import BCHM.Session5.SteinBase
import BCHM.Session5.Relative
import BCHM.Session5.MovDegrees
import BCHM.Session1.BBVeryAmple
import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Choose a boundary reserve before selecting the weights. The same
allowance works for every later choice of the two points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1
variable {k : Type u} [Field k] {X U Z V Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

theorem totalProj : ProjectiveOver (D.a.f ≫ π) :=
  ⟨IsProjectiveMorphism.comp D.a.projective.1 P.projective.1,
    by rw [Category.assoc,P.projective.2,D.a.projective.2]⟩

theorem classIdentity [IsAlgClosed k] {T : Divisor D.W}
    (he : RelLinEq (D.a.f ≫ π) T D.L.D) :
    NumEq (D.a.f ≫ π) (D.L.limit - D.E + D.N) T := by
  have hn := normalOfRegular D.regW
  have rc := Dilution.realCartierOnRegular hn D.regW
  have h := numericalOfLinear _ D.totalProj hn _ _ he
  refine ⟨rc _,fun C hv => ?_⟩
  have h₁ := zeroOnDegree hn C (D.num.2 C)
  have h₂ := D.correction.2 C hv
  have h₃ := h.2 C hv
  rw [sub_zero] at h₂
  rw [show D.L.limit - D.E + D.N - T =
    D.M + (-1 : ℝ) • (D.L.D - D.L.limit + D.M - (D.N-D.E)) + (-1 : ℝ) • (T-D.L.D)
      by simp only [neg_one_smul]; abel,
    linearDegree hn C _ _ _ (rc _) (rc _),linearDegree hn C _ _ _ (rc _) (rc _),h₁,h₂,h₃]
  simp

variable {D}
namespace Series
variable (J : D.Series)

structure Allowance where
  B : Divisor X
  I : Divisor X
  L : Divisor D.W
  Γ : Divisor D.W
  H : Divisor D.W
  G : Divisor D.W
  α : ℝ
  ε : ℝ
  pos : 0 < ε
  reserve : α • I ≤ B
  can : IsCanonical L
  push : PushesTo D.a L P.K
  adj : PullsTo D.a (P.K+B) (L+Γ)
  pullI : PullsTo D.a I H
  pullG : ProperRestriction D.g J.G G
  eff : 0 ≤ J.R + G
  pay : ∀ {s : ℕ} (i : Fin s → ℕ) (m : Fin s → ℝ), (∀ j, 0 < m j) →
    (∑ j, m j * J.t (i j)) < ε →
    ∃ (T : Fin s → Divisor D.W) (N : Divisor D.W) (η : ℝ),
      (∀ j, ProperRestriction D.g (J.term (i j)) (T j)) ∧ 0 ≤ N ∧ 0 < η ∧
      Klt L (Γ - α • H + N + ε • (J.R+G)) ∧
      RelLinEq (D.a.f ≫ π)
        (L + Γ - α • H + N + (∑ j, m j) • (D.L.limit - D.E) + (∑ j, m j • T j) + η • J.A)
        (((∑ j, m j)+1) • D.L.D)

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

set_option maxHeartbeats 1200000 in
theorem allowanceWith (hp : p.Prime) (I : Divisor X) (hi : VeryAmple I) (hei : 0 ≤ I) :
    Nonempty J.Allowance := by
  obtain ⟨B,t,hk,he,ht,hb,_⟩ := reserveBoundary hp P.projective P.qfact P.K P.B I P.klt P.big hei
  have hn := normalOfRegular D.regW
  have rc := Dilution.realCartierOnRegular hn D.regW
  obtain ⟨L,⟨hl,hpush⟩,_⟩ := canonicalLift D.a P.normal hn P.K P.klt.1.2.1
  obtain ⟨U',hu,_,_⟩ := pullbackExists P.normal hn D.a _ hk.1.2.2
  let Γ := U'-L
  have hΓ : PullsTo D.a (P.K+B) (L+Γ) := by simpa [Γ] using hu
  have hlin := upstairsRelation D.a P.normal hn hΓ D.L.d (he.trans P.adjoint)
  have hnum := D.classIdentity hlin
  obtain ⟨H,hH,_,_⟩ := pullbackExists P.normal hn D.a I (realCartier hi.1)
  obtain ⟨G,_,hG⟩ := properExists D.contraction.2.2.1 D.contraction.2.1 (realCartier J.cartierG)
  have hg := add_nonneg J.positiveR (properNonnegative D.contraction.2.2.1
    D.contraction.2.1 hG J.positiveG)
  obtain ⟨n,R,c,C,hC,hc,hT⟩ := J.directions
  let R' : Fin (n+1) → Divisor D.W := Fin.cons J.A R
  obtain ⟨α,δ,_,ha,hd,hpay⟩ := paySmallErrorAny hp P.projective D.a D.regW P.K B I
    hk hi hei ⟨3*t,by positivity,hb⟩ L Γ (L+Γ) H (J.R+G) hl hpush hg hΓ rfl hH
    (n+1) R' (fun _ => rc _)
  obtain ⟨ε,hε,he'⟩ := exists_between (lt_min hd (div_pos hd hC))
  have heδ := (lt_min_iff.mp he').1
  refine ⟨⟨B,I,L,Γ,H,G,α,ε,hε,ha,hl,hpush,hΓ,hH,hG,hg,?_⟩⟩
  intro s i m hm hcost
  have hcost' := (lt_div_iff₀ hC).mp (hcost.trans (lt_min_iff.mp he').2)
  obtain ⟨T,r,hT',hr,heq⟩ := J.weighted hc hT hε heδ i m hm hcost'
  let a := ∑ j, m j
  let M := a • (D.L.limit - D.E) + (∑ j, m j • T j) + ε • J.A
  have hM : NumEq (D.a.f ≫ π) M (a • (L+Γ) + ∑ j, r j • R' j) := by
    have eq : M - (a • (L+Γ) + ∑ j, r j • R' j) =
        a • (D.L.limit - D.E + D.N - (L+Γ)) := by
      unfold M
      rw [add_assoc,heq,← add_assoc,add_sub_add_right_eq_sub,← smul_add,← smul_sub]
    refine ⟨rc _,fun C hv => ?_⟩
    rw [eq,degree_smul hn C (rc _),hnum.2 C hv,mul_zero]
  obtain ⟨N,hN,hM',hklt⟩ := hpay a ε r M hε heδ hr hM
  refine ⟨T,N,ε,hT',hN,hε,hklt,?_⟩
  apply (hM'.add (hlin.smul (a+1))).congrDiff
  unfold M a
  simp only [add_smul,one_smul]
  abel

theorem allowance (hp : p.Prime) : Nonempty J.Allowance := by
  let V := Dimension.CurveTheory.point k
  have ht : ProjectiveOver (U := V) X.toSpec := ⟨P.totalProjective,Category.comp_id _⟩
  obtain ⟨I,hI,he⟩ := effectiveAmple P.normal ht
  have hu : IsIso V.toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨n,_,ha⟩ := BB.veryAmplePower P.normal P.totalProjective (BB.affinePower hu hI)
  exact J.allowanceWith hp _ ha (nsmul_nonneg he n)

end Series

end BCHM.NV.FreeLimit
end
