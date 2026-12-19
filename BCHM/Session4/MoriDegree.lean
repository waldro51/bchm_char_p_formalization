module

public import BCHM.Session4.FinitePrime
public import BCHM.Session1.Normalize
public import BCHM.Foundations
public import BCHM.Session2.FoundationsDegree
import all BCHM.Session1.SystemsCurve
import all BCHM.Session1.SystemsHorizontal
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Foundations Bounded Stacks.Chow
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private def horizontalPart {V : Variety U.F} (j : Prime V → Prime X)
    (hj : Function.Injective j) : Divisor X →ₗ[ℝ] Divisor V where
  toFun A := Finsupp.comapDomain j A hj.injOn
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem twoPointsDegree {F : Type u} [Field F] (V : Variety F)
    (hd : topologicalKrullDim V.S = 1)
    (A : Divisor V) (ha : 0 ≤ A) (P Q : Prime V) (hne : P ≠ Q)
    (hp : A P = 1) (hq : A Q = 1) : 2 ≤ weighted V A := by
  have hs : ({P,Q} : Finset (Prime V)) ⊆ A.support := by
    intro R hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl <;> simp [hp,hq]
  rw [weighted_eq,Finsupp.sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun R _ _ => mul_nonneg (ha R) (Nat.cast_nonneg _)))
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,hp,hq,one_mul,one_mul]
  have h1 : 1 ≤ V.toSpec.residueDegree P.val := positiveDegree hd P
  have h2 : 1 ≤ V.toSpec.residueDegree Q.val := positiveDegree hd Q
  exact_mod_cast (show 2 ≤ V.toSpec.residueDegree P.val + V.toSpec.residueDegree Q.val by omega)

private theorem ampleGenericDegree (hx : IsNormal X.S) (hc : Contraction π)
    (P : Prime X) (hp : Horizontal π P) {V : Variety U.F} (p : V.S ⟶ X.S)
    [IsDominant p] [IsPreimmersion p] (hn : IsNormal V.S) (hv : IsHProjective V.toSpec)
    (hd : topologicalKrullDim V.S = 1) (j : Prime V → Prime X) (hj : Function.Injective j)
    (he : ∀ Q, (j Q).val = p Q.val) (hor : ∀ R, R ∈ Set.range j ↔ Horizontal π R)
    {A : Divisor X} (ha : Ample π A) : 0 < weighted V (horizontalPart j hj A) := by
  have pos {H : Divisor X} (hH : AmpleCartier π H) : 0 < weighted V (horizontalPart j hj H) := by
    obtain ⟨m,s,hm,hs,hsec,Q,hQ,hpos⟩ := horizontalSection hx hc P hp hH
    obtain ⟨R,hr⟩ := (hor Q).mpr hQ
    obtain ⟨G,hG,_⟩ := principalExists (dominantFunctionFieldMap p s)
      ((map_ne_zero_iff _ (dominantFunctionFieldMap p).injective).mpr hs)
    let B := G + m • horizontalPart j hj H
    have heq (T : Prime V) : B T = (ord (j T) s : ℝ) + m * H (j T) := by
      unfold B
      rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hG.2]
      change (V.S.ord (dominantFunctionFieldMap p s) T.val : ℝ) + _ =
        (X.S.ord s (j T).val : ℝ) + _
      rw [he,ord_dominantFunctionFieldMap_of_isPreimmersion]
      rfl
    have hb (T : Prime V) : 0 ≤ B T := by
      rw [heq]
      exact hsec _ ((hor _).mp ⟨T,rfl⟩)
    have hr' : 0 < B R := by rw [heq,hr]; exact hpos
    have hpos' : 0 < weighted V B := by
      rw [weighted_eq,Finsupp.sum]
      exact Finset.sum_pos' (fun T _ => mul_nonneg (hb T) (Nat.cast_nonneg _))
        ⟨R,Finsupp.mem_support_iff.mpr hr'.ne',mul_pos hr' (Nat.cast_pos.mpr (positiveDegree hd R))⟩
    rw [show B = G + _ from rfl,map_add,map_nsmul,nsmul_eq_mul,
      principalTotal hn hd hv hG,zero_add] at hpos'
    exact pos_of_mul_pos_right hpos' (Nat.cast_nonneg _)
  obtain ⟨r,c,H,hh,rfl⟩ := ha
  rw [map_sum,map_sum]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [map_smul,map_smul,smul_eq_mul]
  exact mul_pos (hh i).1 (pos (hh i).2)

set_option maxHeartbeats 1000000 in
/-- On the ordinary generic curve the anti-adjoint has positive degree.
Two distinct horizontal unit components already contribute at least two. -/
theorem moriNonDisjoint [IsAlgClosed k] (hc : Contraction π)
    (hd : topologicalKrullDim U.S < topologicalKrullDim X.S)
    {K Δ : Divisor X} (h : Dlt K Δ) (ha : Ample π (-(K+Δ)))
    (P Q : Prime X) (hp : Δ P = 1) (hq : Δ Q = 1)
    (hp' : Ample π P.divisor) (hfin : ∀ y : U.S, (Q.locus ∩ π ⁻¹' {y}).Finite) :
    ¬ Disjoint P.locus Q.locus := by
  intro hdis
  have hx := h.1.2.1.1
  have hpH := amplePrimeHorizontal hx hc hd P hp'
  obtain ⟨hd',hqH⟩ := finitePrimeHorizontal hc.1 Q hd hfin
  have hne : P ≠ Q := by
    rintro rfl
    exact Set.disjoint_left.mp hdis (subset_closure (Set.mem_singleton _))
      (subset_closure (Set.mem_singleton _))
  obtain ⟨V,p,hn,hv,hs,_,hgen⟩ := Session1.ordinary_fibre hx hc
  have hdV : topologicalKrullDim V.S = 1 := by
    have hdim := (Session1.ordinary_dimension hc).symm.trans hd'
    rw [← hs.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq] at hdim
    obtain ⟨d,ed⟩ := dimensionNatural V
    obtain ⟨e,ee⟩ := dimensionNatural U
    rw [ed,ee] at hdim
    have hde : d + e = e + 1 := by exact_mod_cast hdim
    rw [ed,show d = 1 by omega,Nat.cast_one]
  let G : GenericCurve π := ⟨V,p,hs,hdV,hn,hv⟩
  obtain ⟨h0,D,htr,hD⟩ := localizeDualizing hx hc G K h.1.2.1.2.1
  have hdeg := (canonicalLowerBound hn hv hdV h0 D hD).1
  have : IsDominant p := ((tfae_isDominant_of_isIntegral p).out 1 2).mpr hgen
  have : IsPreimmersion p := MorphismProperty.of_isPullback hs.flip inferInstance
  obtain ⟨j,hj,he,hor⟩ := horizontalPrimes π p hs
  have heq : horizontalPart j hj K = D := by
    ext T
    exact (htr T (j T) (he T).symm).symm
  have hdeg' : Foundations.curveDegree D = weighted V D := by
    rw [weighted_eq]
    unfold Foundations.curveDegree
    refine Finsupp.sum_congr ?_
    intro T _
    rw [show V.toSpec.residueDegree T.val = pointDegree T from specDegree T]
  obtain ⟨P',hP⟩ := (hor P).mpr hpH
  obtain ⟨Q',hQ⟩ := (hor Q).mpr hqH
  have hsum := twoPointsDegree V hdV (horizontalPart j hj Δ) (fun T => h.1.1 (j T)) P' Q'
    (fun he' => hne (hP.symm.trans ((congrArg j he').trans hQ)))
    (show Δ (j P') = 1 by rw [hP,hp]) (show Δ (j Q') = 1 by rw [hQ,hq])
  have hpos := ampleGenericDegree hx hc P hpH p hn hv hdV j hj he hor ha
  rw [map_neg,map_add,heq,map_neg,map_add,← hdeg'] at hpos
  linarith [Nat.cast_nonneg (α := ℝ) (hZero D)]

end BCHM.Session4
end
