module
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import StacksFrontier.RingTheory.Nagata.FiniteType
public import StacksFrontier.RingTheory.Nagata.Examples
import StacksFrontier.RingTheory.Nagata.IntegralClosure

/-!
A finite module bound for sections. Introduce one auxiliary variable S.
If the possible local denominators are a finite set u, it suffices to
show xS integral over A[uS]. Taking the coefficient of S in the finite
normalization bounds all such x by a single finite A-submodule.
-/
@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
universe u
namespace BCHM.Residues
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem nagataOfFinite (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (h : IsNagataRing A) : IsNagataRing B :=
  by
    have ht : IsNagataRing A ↔
        ∀ (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R], IsNagataRing R :=
      (isNagataRing_tfae (R := A)).out 1 2
    exact ht.mp h B

theorem closureFinite (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [IsNagataRing A] [IsDomain B] [Algebra.EssFiniteType A B] :
    Module.Finite A (integralClosure A B) :=
  IsIntegralClosure.finite_of_essFiniteType_of_isReduced (R := A) (S := B)
    (A := integralClosure A B) IsNagataRing.isJapaneseRing_quotient

def weight (A : Type u) [CommRing A] [Algebra A B] (U : Set B) : Subalgebra A B[X] :=
  Algebra.adjoin A ((fun x => C x * X) '' U)

theorem weightBound (U : Set B) (P Q : Submodule A B)
    (hm : ∀ x ∈ U, ∀ y ∈ P, x*y ∈ Q)
    {a : B[X]} (ha : a ∈ weight A U) :
    ∀ p : B[X], p.coeff 0 ∈ P → p.coeff 1 ∈ Q →
      (a*p).coeff 0 ∈ P ∧ (a*p).coeff 1 ∈ Q := by
  unfold weight at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    intro p hp _
    rw [mul_coeff_zero, mul_coeff_one, coeff_C_mul_X, coeff_C_mul_X]
    simp only [zero_ne_one, ↓reduceIte, zero_mul, zero_add]
    exact ⟨P.zero_mem, hm x hx _ hp⟩
  | algebraMap a =>
    intro p hp hq
    rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply]
    exact ⟨P.smul_mem _ hp, Q.smul_mem _ hq⟩
  | add a b _ _ ha hb =>
    intro p hp hq
    rw [add_mul, coeff_add, coeff_add]
    exact ⟨P.add_mem (ha _ hp hq).1 (hb _ hp hq).1, Q.add_mem (ha _ hp hq).2 (hb _ hp hq).2⟩
  | mul a b _ _ ha hb =>
    intro p hp hq
    rw [mul_assoc]
    exact ha _ (hb _ hp hq).1 (hb _ hp hq).2

theorem finiteWeight (A : Type u) [CommRing A] [Algebra A B]
    [IsNagataRing A] [IsDomain B] [Algebra.EssFiniteType A B] (U : Set B) (hu : U.Finite) :
    ∃ Q : Submodule A B, Q.FG ∧ ∀ x : B, IsIntegral (weight A U) (C x * X) → x ∈ Q := by
  let R := weight A U
  have : Algebra.FiniteType A R := Algebra.FiniteType.adjoin_of_finite (hu.image _)
  have : IsNagataRing R := nagataOfFinite A R inferInstance
  have : Algebra.EssFiniteType A B[X] := Algebra.EssFiniteType.comp A B B[X]
  have : Algebra.EssFiniteType R B[X] := Algebra.EssFiniteType.of_comp A R B[X]
  have hfin := closureFinite R B[X]
  have hfg : (integralClosure R B[X]).toSubmodule.FG :=
    Module.Finite.iff_fg.mp hfin
  obtain ⟨s, hs⟩ := hfg
  let P (i : ℕ) := Submodule.span A ((fun p : B[X] => p.coeff i) '' (s : Set B[X]))
  have hp (i : ℕ) : (P i).FG := Submodule.fg_span (s.finite_toSet.image _)
  let Q := P 1 ⊔ Submodule.span A U * P 0
  have hm : ∀ x ∈ U, ∀ y ∈ P 0, x*y ∈ Q := fun _ hx _ hy =>
    Submodule.mem_sup_right (Submodule.mul_mem_mul (Submodule.subset_span hx) hy)
  refine ⟨Q, (hp 1).sup ((Submodule.fg_span hu).mul (hp 0)), fun x hx => ?_⟩
  have hc : C x * X ∈ Submodule.span R (s : Set B[X]) := by rw [hs]; exact hx
  suffices h : ∀ p ∈ Submodule.span R (s : Set B[X]), p.coeff 0 ∈ P 0 ∧ p.coeff 1 ∈ Q by
    simpa [coeff_C_mul_X] using (h _ hc).2
  intro p h
  induction h using Submodule.span_induction with
  | mem p h =>
    exact ⟨Submodule.subset_span ⟨p,h,rfl⟩, Submodule.mem_sup_left (Submodule.subset_span ⟨p,h,rfl⟩)⟩
  | zero => simp
  | add p q _ _ hp hq =>
    rw [coeff_add, coeff_add]
    exact ⟨(P 0).add_mem hp.1 hq.1, Q.add_mem hp.2 hq.2⟩
  | smul r p _ hp => exact weightBound U (P 0) Q hm r.property p hp.1 hp.2

theorem integralOfValuations {L : Type u} [Field L] [Algebra B L] [Algebra A L]
    [IsScalarTower A B L] [FaithfulSMul B L] {x : B}
    (h : ∀ V : ValuationSubring L, (∀ a : A, algebraMap A L a ∈ V) →
      algebraMap B L x ∈ V) : IsIntegral A x := by
  apply (isIntegral_algebraMap_iff (B := L)).mp
  change algebraMap B L x ∈ (integralClosure A L).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure A L).toSubring), Subring.mem_iInf]
  exact fun V => h V.val (fun a => V.property (isIntegral_algebraMap (x := a)))

theorem weightedIntegral {L : Type u} [Field L] [Algebra B[X] L] [FaithfulSMul B[X] L]
    (A : Type u) [CommRing A] [Algebra A B] (U : Set B) (x : B)
    (h : ∀ V : ValuationSubring L,
      (∀ a : A, algebraMap B[X] L (C (algebraMap A B a)) ∈ V) →
      (∀ y ∈ U, algebraMap B[X] L (C y * X) ∈ V) →
      algebraMap B[X] L (C x * X) ∈ V) :
    IsIntegral (weight A U) (C x * X) := by
  apply integralOfValuations (L := L)
  intro V hv
  exact h V (fun a => hv ⟨_, (weight A U).algebraMap_mem a⟩)
    (fun y hy => hv ⟨_, Algebra.subset_adjoin ⟨y,hy,rfl⟩⟩)

end BCHM.Residues
end
end
