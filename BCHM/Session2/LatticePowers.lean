module

import BCHM.Session3.Frames
public import BCHM.Session2.LatticeClear
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Ring

/-! Finite generators for regular functions over their Frobenius powers.
Choose generators on an affine chart and absorb the denominator of a germ
into its numerator before expanding in those generators. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p] [Fact p.Prime]

private theorem finitePowers (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [CharP R p] (e : ℕ) :
    ∃ (l : ℕ) (b : Fin l → R), ∀ f : R, ∃ c : Fin l → R, f = ∑ i, c i ^ (p^e) * b i := by
  have hq := pow_pos (Fact.out : p.Prime).pos e
  let S := Algebra.adjoin k (Set.range (fun x : R => x^(p^e)))
  have hs (x : R) : x^(p^e) ∈ S := Algebra.subset_adjoin ⟨x,rfl⟩
  have he (x : R) (hx : x ∈ S) : ∃ y : R, y^(p^e) = x := by
    induction hx using Algebra.adjoin_induction with
    | mem _ h => exact h
    | algebraMap a =>
      obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hq
      exact ⟨algebraMap k R b,(map_pow _ _ _).symm⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      exact ⟨a+b,add_pow_expChar_pow _ _ _ _⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      exact ⟨a*b,mul_pow _ _ _⟩
  have : Module.Finite S R := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨⟨fun x => IsIntegral.of_pow hq (isIntegral_algebraMap (R := S) (A := R)
      (x := ⟨_,hs x⟩))⟩,Algebra.FiniteType.of_restrictScalars_finiteType k S R⟩
  obtain ⟨l,b,hb⟩ := Module.Finite.exists_fin (R := S) (M := R)
  refine ⟨l,b,fun f => ?_⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp
    (show f ∈ Submodule.span S (Set.range b) by rw [hb]; trivial)
  choose c hc using fun i => he _ (a i).property
  exact ⟨c,ha.symm.trans (Finset.sum_congr rfl fun i _ => by rw [hc]; rfl)⟩

theorem regularPowers {X : Variety k} {U : X.S.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (p : ℕ) [CharP k p] [Fact p.Prime] (e : ℕ) :
    ∃ (l : ℕ) (b : Fin l → X.F), ∀ x ∈ U,
      (∀ i, Reg x (b i)) ∧ ∀ f : X.F, Reg x f →
        ∃ c : Fin l → X.F, (∀ i, Reg x (c i)) ∧ f = ∑ i, c i ^ (p^e) * b i := by
  have := X.locallyFiniteType
  let u := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp u.hom).toAlgebra
  have he : u.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso u).2
  have : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  have : CharP Γ(X.S,U) p := CharP.of_ringHom_of_ne_zero (algebraMap k Γ(X.S,U)) _
    (Fact.out : p.Prime).ne_zero
  obtain ⟨l,b,hb⟩ := finitePowers (p := p) k Γ(X.S,U) e
  let φ := X.S.germToFunctionField U
  refine ⟨l,fun i => φ (b i),fun x hx => ⟨fun i => regSection hx _,fun f hf => ?_⟩⟩
  obtain ⟨s,hs,g,hg⟩ := clearReg hu hx _ hf
  change φ g = φ s*f at hg
  have hs0 : φ s ≠ 0 := by
    dsimp only [φ]
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hx]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen s x hx).mp hs).ne_zero
  have hq := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨c,hc⟩ := hb (s^(p^e-1)*g)
  refine ⟨fun i => (φ s)⁻¹ * φ (c i),fun i => (ringAt x).mul_mem (regInv hs) (regSection hx _),?_⟩
  calc
    f = (φ s)⁻¹ ^ (p^e) * φ (s^(p^e-1)*g) := by
      rw [map_mul,map_pow,hg,← mul_assoc (φ s ^ _),← pow_succ,Nat.sub_add_cancel hq,
        inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hs0)]
    _ = _ := by
      rw [hc,map_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_pow,mul_pow,mul_assoc]

end BCHM.Comparison.Lattice
end
