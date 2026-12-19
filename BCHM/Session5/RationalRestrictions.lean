module

public import BCHM.Session5.CurveRestrictions
public import BCHM.Session5.Completion
import BCHM.Session5.Products
import BCHM.Session1.BBPlaces
import BCHM.Session1.FrameRelations
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! On a rational curve the sum of the coefficients classifies line bundles.
Take products of affine linear functions with their common pole at infinity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Completion
open BB.Line NV Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
attribute [local instance] Variety.scalars

theorem rationalPrincipal (R : Curve X) (hr : R.Rational) (D : Divisor R.T)
    (hc : Cartier D) (hd : D.sum (fun _ t => t) = 0) : ∃ s, Principal D s := by
  obtain ⟨t,ht⟩ := hr
  change Parameter R.T t at ht
  obtain ⟨P₀⟩ := hasPrime R.dim
  obtain ⟨e,he⟩ := ht.places R.normal R.proper R.dim P₀
  let f (P : Prime R.T) : R.T.F := match e P with
    | none => 1
    | some a => t + algebraMap k R.T.F a
  have hne (P) : f P ≠ 0 := by
    unfold f
    cases e P with
    | none => exact one_ne_zero
    | some a => exact ht.shift R.normal P₀ a
  have ho (P Q) : ord Q (f P) =
      (if P = Q then 1 else 0) - (if e Q = none then 1 else 0) := by
    unfold f
    rw [show (if P = Q then 1 else 0 : ℤ) = if e P = e Q then 1 else 0 by simp]
    cases hP : e P with
    | none => cases e Q <;> simp [ord]
    | some a =>
      change ord Q (t + algebraMap k R.T.F a) = _
      rw [he]
      cases e Q <;> simp [signature]
  choose m hm using Comparison.integralOfCartier hc
  refine ⟨∏ P ∈ D.support, (f P) ^ m P,Finset.prod_ne_zero_iff.mpr
    (fun P _ => zpow_ne_zero _ (hne P)),fun Q => ?_⟩
  rw [ord,Scheme.ord_prod _ _ _ (fun P _ => zpow_ne_zero _ (hne P)),Int.cast_sum]
  have h : ∑ P ∈ D.support, D P = 0 := hd
  unfold ord at ho
  simp_rw [Scheme.ord_zpow,Int.cast_mul,← hm,ho,Int.cast_sub,Int.cast_ite,
    Int.cast_one,Int.cast_zero,mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,h,zero_mul,sub_zero]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
  split
  · rfl
  · exact Finsupp.notMem_support_iff.mp ‹_›

/-- Twist in the rational direction before applying see-saw. -/
theorem rationalClasses (R : Curve X) (hr : R.Rational)
    (hs : Regular Y) (Q : Product R.T Y) (D : Divisor Q.W) (hc : Cartier D)
    (saw : ∀ (P : Product Y R.T) (F : Divisor P.W), Cartier F →
      (∀ x : Y.S, IsClosed ({x} : Set Y.S) → P.atFirst F x 0) →
      ∃ A : Divisor Y, RestrictsCartier P.fst A F) :
    ∃ A : Divisor Y, ∀ x : R.T.S, IsClosed ({x} : Set R.T.S) → Q.atFirst D x A := by
  have hr' := regularCurve R.normal R.dim
  obtain ⟨E,H,hH,hz⟩ := normalize Q.swap hr' R.dim R.proper D hc
  change Divisor Q.W at H
  have h0 (x : Y.S) (hx : IsClosed ({x} : Set Y.S)) : Q.swap.atFirst (D + H) x 0 := by
    obtain ⟨F,⟨i,hi,hi',hF⟩,hs⟩ := hz x hx
    obtain ⟨t,ht⟩ := rationalPrincipal R hr F hF.2.1 hs
    refine ⟨i,hi,hi',?_⟩
    have h := restrict_add hF (restrict_neg (principalRestriction i ht))
    simp at h
    exact h
  obtain ⟨A,hA⟩ := saw Q.swap _ (cartier_add hc hH.2.1) h0
  change RestrictsCartier Q.snd A (D+H) at hA
  change RestrictsCartier Q.fst E H at hH
  refine ⟨A,fun x hx => ?_⟩
  obtain ⟨i,hi,hx'⟩ := Q.firstSection x hx
  have hrA : RestrictsCartier i (D+H) A := by
    refine restrictCartierThrough (normalOfRegular hs) hA ?_
    rw [hi]
    have e : openDiv (𝟙 Y.S) A = A := by ext; rfl
    exact e ▸ openCartier (𝟙 Y.S) hA.1
  have hrH : RestrictsCartier i H 0 := restrictCartierThrough R.normal hH
    (constant _ hH.1 (fun y z => (hx' y).trans (hx' z).symm))
  refine ⟨i,hi,hx',?_⟩
  simpa using restrict_add hrA (restrict_neg hrH)

/-- The parameter of a fixed line bundle in a Jacobian is unique. -/
theorem noRational (hs : Regular Y) (hd : topologicalKrullDim Y.S = 1)
    (hp : IsHProjective Y.toSpec) (J : Jacobian Y) (R : Curve J.J) (hr : R.Rational)
    (saw : ∀ (P : Product Y R.T) (F : Divisor P.W), Cartier F →
      (∀ x : Y.S, IsClosed ({x} : Set Y.S) → P.atFirst F x 0) →
      ∃ A : Divisor Y, RestrictsCartier P.fst A F) : False := by
  have hn := normalOfRegular hs
  obtain ⟨Q⟩ := Product.exists_product R.normal hn
  have he : (Q.fst ≫ R.f) ≫ J.J.toSpec = Q.snd ≫ Y.toSpec := by
    rw [Category.assoc,R.overK,Q.square.w]
  let u := J.P.square.lift _ _ he
  have h₁ : u ≫ J.P.fst = Q.fst ≫ R.f := J.P.square.lift_fst _ _ _
  have h₂ : u ≫ J.P.snd = Q.snd := J.P.square.lift_snd _ _ _
  obtain ⟨D,hD⟩ := restrictCartier_exists J.P.normal u J.cartier
  obtain ⟨A,hA⟩ := rationalClasses R hr hs Q D hD.2.1 saw
  have h (x : R.T.S) (hx : IsClosed ({x} : Set R.T.S)) : J.P.atFirst J.D (R.f x) A := by
    obtain ⟨i,hi,hx',ha⟩ := hA x hx
    refine ⟨i ≫ u,by rw [Category.assoc,h₂,hi],fun y => ?_,along J.P.normal Q.normal hD ha⟩
    rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,h₁,Scheme.Hom.comp_apply,hx']
  obtain ⟨p,hp'⟩ := closedPoints_nonempty R.T.S
  have hpc := NR.closedImage R.f R.overK p hp'
  obtain ⟨i,hi,hi',ha⟩ := h p hp'
  obtain ⟨B,⟨j,hj,hj',hb⟩,hdeg⟩ := J.zero _ hpc
  have e := firstUnique J.P hpc hi hi' hj hj'
  subst j
  obtain ⟨_,hz⟩ := linear J.P.normal ha hb
  have hdeg' := Dimension.CurveTheory.principalTotal hp hd hn hz
  rw [Dimension.CurveTheory.totalSub] at hdeg'
  have hta : A.sum (fun _ t => t) = 0 := (sub_eq_zero.mp hdeg').trans hdeg
  have hu := J.points A ha.2.1 hta
  have := NR.varietyFiniteType R.T
  have := LocallyOfFiniteType.jacobsonSpace R.T.toSpec
  have hall (x : R.T.S) : R.f x = R.f p := by
    by_contra hne
    obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
      (Z := R.f ⁻¹' ({R.f p} : Set J.J.S)ᶜ) ⟨x,hne⟩
      (hpc.isOpen_compl.preimage R.f.continuous).isLocallyClosed
    exact hy (hu.unique ⟨NR.closedImage R.f R.overK y hc,h y hc⟩ ⟨hpc,h p hp'⟩)
  obtain ⟨x,y,hne⟩ := R.nonconstant
  exact hne ((hall x).trans (hall y).symm)

end BCHM.NR.Completion
end
