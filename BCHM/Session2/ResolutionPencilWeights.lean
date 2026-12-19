module

import BCHM.Session3.AmpleModels
public import BCHM.Types.Induction
public import BCHM.Session2.ResolutionPencilPole
public import BCHM.Session2.ResolutionPencilGlobal
import BCHM.Session2.ResolutionComposite
import BCHM.Bridge
import BCHM.Session4.ExDimension
import BCHM.Session4.ExRationalLC
import BCHM.Session5.Principal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! On a small ample model of the pencil, identify the transform of
the pencil weight minus the indicated multiple of the exceptional floor
with the pullback of the pole divisor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session4 Session1
variable {k : Type u} [Field k] {X Y Z W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}

structure Data (B : Pencil J) where
  Z : Variety k
  a : Modification Z B.V
  normal : IsNormal Z.S
  small : Small a
  M : Divisor Z
  integral : IntegralDiv M
  ample : Ample a.f M
  F : Prime Z
  floor : B.f.f B.E.val = a.f F.val
  coeff : ∀ (P : Prime B.Y) (Q : Prime Z), B.f.f P.val = a.f Q.val → B.P P = M Q

variable {B : Pencil J}

theorem ampleModel [IsAlgClosed k] (B : Pencil J) (hb : B.Properties)
    (hfg : FinitelyGeneratedOver B.f.f B.P) : Nonempty (Data B) := by
  obtain ⟨H,hH⟩ := FanDescent.pushDivisor B.f B.gw.1 B.P
  have hi := hb.2.2.2.2.1
  have h : IntegralDiv H := by
    intro P
    obtain ⟨Q,hQ⟩ := (B.f.primeOver B.gw.1 P).exists
    rw [← hH _ _ hQ]
    exact hi Q
  obtain ⟨Z,a,M,hz,ha,hM,hamp⟩ := globalModel B.f B.gw.1 hb.2.1 h hH hfg
  obtain ⟨F,hF⟩ := (a.primeOver B.gw.1 ⟨_,hb.2.1 B.E⟩).exists
  refine ⟨Z,a,hz,ha,M,?_,hamp,F,hF.symm,fun P Q he => ?_⟩
  · intro Q
    let R : Prime B.V := ⟨_,ha Q⟩
    rw [hM R Q rfl]
    exact h R
  · let R : Prime B.V := ⟨_,ha Q⟩
    exact (hH R P he).trans (hM R Q rfl).symm

namespace Data
variable (R : Data B)

abbrev π := composeModification R.a B.s

theorem qCartier : QCartier R.M := by
  have hr : RationalDiv R.M := by
    intro P
    obtain ⟨n,hn⟩ := R.integral P
    exact ⟨n,by simp [hn]⟩
  obtain ⟨n,hn,ha⟩ := Session3.Models.ampleMultiple hr R.ample
  exact ⟨n,hn,ha.1⟩

def field : B.Y.F ≃+* R.Z.F := B.f.pull.symm.trans R.a.pull

theorem ord_eq (P : Prime B.Y) (Q : Prime R.Z) (h : B.f.f P.val = R.a.f Q.val)
    (t : B.Y.F) : ord Q (R.field t) = ord P t := by
  let L : Prime B.V := ⟨_,R.small Q⟩
  change ord Q (R.a.pull (B.f.pull.symm t)) = _
  rw [R.a.ord_pull B.gw.1 R.normal Q L rfl,← B.f.ord_pull B.gw.1 B.gx.1 P L h,
    B.f.pull.apply_symm_apply]

theorem returnFG [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hr : RankOne D.f.f) (hb : B.Properties)
    (hs : SemiampleQ R.π.f R.M) : HasFlip D := by
  have hx := D.dlt.1.2.1.1
  let b := composeModification B.f B.s
  have he := FanDescent.agreesPull D.f b B.r hx B.gx.1 B.comm.symm B.pull
  obtain ⟨H,hH⟩ := FanDescent.pushDivisor B.f B.gw.1 B.P
  have hM : PushesTo R.a R.M H := by
    intro P Q hQ
    obtain ⟨L,hL⟩ := (B.f.primeOver B.gw.1 P).exists
    exact (R.coeff L Q (hL.trans hQ.symm)).symm.trans (hH P L hL)
  have hB := FanDescent.agreesSmall B.s b B.f B.gw.1 rfl hb.2.1 hH
  have hR := FanDescent.agreesSmall B.s R.π R.a B.gw.1 rfl R.small hM
  have hfg := hR.finite (semiampleAlgebra R.π.projective R.normal R.M hs)
  have ha : FanDescent.Agrees b B.P B.s H := fun V n s => (hB V n s).symm
  have hi : IntegralDiv C.P := by
    intro P
    obtain ⟨n,hn⟩ := primeIntegral D.S P
    have he := C.divt.2 P
    rw [Finsupp.sub_apply,hn] at he
    exact ⟨n - ord P C.t,by rw [Int.cast_sub]; linarith⟩
  exact FanDescent.flipOfFG hp dim prior hd D hr C.P hi ⟨_,C.divt⟩ (he.finite (ha.finite hfg))

theorem weight (hb : B.Properties) {A : Divisor B.V}
    (hA : Pole (B.s.pull (D.f.pull.symm J.μ)) A) {H : Divisor R.Z}
    (hH : PullsTo R.a A H) :
    LinEq (J.m • R.M) (H + (J.m * J.a) • R.F.divisor) := by
  obtain ⟨_,_,_,_,_,_,_,S,T,hS,hT,hS',_,hmu,_⟩ := hb
  have hst : S ≠ T := by
    intro e
    exact D.distinct (Subtype.ext (hS.symm.trans ((congrArg (fun P : Prime B.Y =>
      B.r.f P.val) e).trans hT)))
  let u := B.s.pull (D.f.pull.symm J.μ)
  have hu : B.f.pull u = B.r.pull J.μ := by
    unfold u
    rw [Modification.pull_comp B.s B.f
      (composeModification B.r D.f) B.comm,← Modification.pull_comp D.f B.r _ rfl,
      D.f.pull.apply_symm_apply]
  have ht := (map_ne_zero_iff _ B.r.pull.injective).mpr C.divt.1
  let t := R.field (B.r.pull C.t)
  have ht' : t ≠ 0 := (map_ne_zero_iff _ R.field.injective).mpr ht
  refine ⟨(t^J.m)⁻¹,inv_ne_zero (pow_ne_zero _ ht'),fun Q => ?_⟩
  let V : Prime B.V := ⟨_,R.small Q⟩
  obtain ⟨P,hP⟩ := (B.f.primeOver B.gw.1 V).exists
  have he : B.f.f P.val = R.a.f Q.val := hP
  have he' : B.E = P ↔ R.F = Q := by
    constructor
    · intro h
      exact (R.a.primeOver B.gw.1 V).unique (R.floor.symm.trans (h.symm ▸ hP)) rfl
    · intro h
      exact (B.f.primeOver B.gw.1 V).unique (R.floor.trans (congrArg
        (fun L : Prime R.Z => R.a.f L.val) h)) hP
  have hE : B.E.divisor P = R.F.divisor Q := by
    simp only [Prime.divisor,Finsupp.single_apply,he']
  have ha : H Q = (J.m • S.divisor) P := by
    rw [hH.pushesTo B.gw.1 R.normal V Q rfl,hA V,
      ← B.f.ord_pull B.gw.1 B.gx.1 P V hP,hu,← hmu.2 P,Finsupp.sub_apply]
    by_cases h : S = P
    · subst P
      simp [Prime.divisor,hst.symm,nsmul_eq_mul]
    have hn : 0 ≤ J.l • T.divisor := smul_nonneg (Nat.zero_le _) (primeEffective _)
    have hz : (J.m • S.divisor) P = 0 := by simp [Prime.divisor,h]
    rw [hz,sub_zero,max_eq_right (neg_nonpos.mpr (hn P))]
  have hp := (hS' P).add_smul (B.pull P) (-1)
  rw [neg_one_smul,← sub_eq_add_neg] at hp
  have ho : S.divisor P + J.a * R.F.divisor Q - R.M Q = (ord Q t : ℝ) := by
    rw [show ord Q t = ord P (B.r.pull C.t) from R.ord_eq P Q he _]
    have e := hp.unique (EquationOn.pullCoeff (V := ⊤)
      ⟨C.divt.1,fun P _ => C.divt.2 P⟩ B.r P trivial) D.dlt.1.2.1.1
    simpa [Finsupp.add_apply,nsmul_eq_mul,hE,R.coeff P Q he,sub_eq_add_neg] using e
  rw [Finsupp.sub_apply,Finsupp.add_apply,ha]
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul,ord,Scheme.ord_inv,
    Scheme.ord_pow,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
  unfold ord at ho
  linear_combination -(J.m : ℝ) * ho

end Data
end BCHM.Comparison.PencilReturn
end
end
