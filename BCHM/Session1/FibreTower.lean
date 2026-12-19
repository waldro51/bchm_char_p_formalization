module

import Mathlib.Algebra.CharP.Algebra
public import BCHM.Session1.FibreTransfer
import BCHM.Session1.FibreWeil
import BCHM.Session1.Tower
import BCHM.Session3.Frames
import BCHM.Resolution
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Transfer to the normalized geometric generic fibre. Finite purely
inseparable steps either have integral base change or induce isomorphisms
on all stalks. The final extension has integral base change by descent
of geometric reducedness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Transport
open BCHM.Generic

variable {k L : Type u} [Field k] [Field L] {X : Variety k} {Y : Variety L}

open Stacks.HProjective
variable {p : ℕ} {Ω : Type u} [Field Ω] {T : Variety Ω} {U : Variety k} {π : X.S ⟶ U.S}

theorem Transfers.comp {a : FieldMap Y X} {b : FieldMap T Y} {c : FieldMap T X}
    (ha : Transfers p a) (hb : Transfers p b) (h : b.PreservesPrimes)
    (hf : b.f ≫ a.f = c.f) (hi : b.i.comp a.i = c.i) :
    Transfers p c := by
  intro φ
  obtain ⟨θ,hθ⟩ := ha φ
  obtain ⟨τ,hτ⟩ := hb θ
  refine ⟨τ,?_⟩
  intro Q t ht
  rw [← hi,RingHom.comp_apply]
  apply hτ
  obtain ⟨P,e,hP⟩ := h Q
  rw [← hf,Scheme.Hom.comp_apply,hP.2.1] at ht
  rw [hP.2.1]
  exact hθ P _ ht

private theorem transfer_finite_aux (hp : p.Prime) (n : ℕ) :
    ∀ {k : Type u} [Field k] [CharP k p] {X : Variety k},
      IsNormal X.S → IsHProjective X.toSpec → ∀ (a : ConstantChange X Y),
      (letI := a.i₀.toAlgebra; Module.Finite k L ∧ Module.finrank k L = n) →
      (∀ z : L, ∃ e : ℕ, z^(p^e) ∈ Set.range a.i₀) →
      Transfers p a.toFieldMap := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k _ _ X hx hpX a hd hi
    letI := a.i₀.toAlgebra
    letI : Fact p.Prime := ⟨hp⟩
    have : Module.Finite k L := hd.1
    have : IsPurelyInseparable k L := (isPurelyInseparable_iff_pow_mem k p).mpr hi
    by_cases h : Function.Surjective (algebraMap k L)
    · have : IsIso (CommRingCat.ofHom a.i₀) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr ⟨a.i₀.injective,h⟩
      have : IsIso a.b := MorphismProperty.of_isPullback a.square.flip
        (inferInstance : IsIso (Spec.map (CommRingCat.ofHom a.i₀)))
      have : Nonempty a.Z := ⟨a.j (genericPoint Y.S)⟩
      exact transfer_integral hp a (isIntegral_of_isOpenImmersion a.b) (.inl hd.1)
    obtain ⟨M,hm,hpow,hlt⟩ := Session1.first_step (L := L) hp h
    obtain ⟨V,b,c,hb,hc,hf,hi',_⟩ := constantFactor hpX a (algebraMap k M) (algebraMap M L)
      (RingHom.ext fun x => by rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k M L]; rfl)
      (by rw [toAlgebra_algebraMap]; infer_instance) (by rw [toAlgebra_algebraMap]; infer_instance)
    have hfM : Module.Finite k M := inferInstance
    have hfL : Module.Finite M L := inferInstance
    have hstep : Transfers p b.toFieldMap := by
      rcases primeExtension hp hx b (by rw [hb,toAlgebra_algebraMap]; exact ⟨hfM,hm⟩)
        (by rw [hb]; exact hpow) with hint|hiso
      · exact transfer_integral hp b hint (.inl (by rw [hb,toAlgebra_algebraMap]; exact hfM))
      exact transfer_local p b.toFieldMap (fun x => inferInstanceAs (IsIso (b.f.stalkMap x)))
    have : CharP M p := charP_of_injective_ringHom (algebraMap k M).injective p
    have hlt' : Module.finrank M L < n := hlt.trans_eq hd.2
    have hrem := ih _ hlt' b.normal b.projective c
      (by rw [hc,toAlgebra_algebraMap]; exact ⟨hfL,rfl⟩)
      (by rw [hc]; exact fun z => IsPurelyInseparable.pow_mem M p z)
    exact hstep.comp hrem (preservePrimes b.normal c) hf hi'

theorem transfer_algebraic [CharP k p] [Fact p.Prime] [IsAlgClosed Ω]
    (hp : (frobenius k p).Finite) (hx : IsNormal X.S)
    (hpr : IsHProjective X.toSpec) (a : ConstantChange X T) : Transfers p a.toFieldMap := by
  have hp' : p.Prime := Fact.out
  obtain ⟨M,hM,V,b,c,hb,hpow,hi,hf,hi',_⟩ := finiteStage hp' hx hpr a
  letI := b.i₀.toAlgebra
  have : Module.Finite k M := hb
  have : CharP M p := charP_of_injective_ringHom b.i₀.injective p
  have hm := finiteFrobeniusExtension hp M (IntermediateField.fg_top k M)
  have hstep := transfer_finite_aux hp' (Module.finrank k M) hx hpr b ⟨hb,rfl⟩ hpow
  exact hstep.comp (transfer_integral hp' c hi (.inr ⟨inferInstance,hm⟩))
    (preservePrimes b.normal c) hf hi'

theorem finite_function [PerfectField k] [CharP k p] [Fact p.Prime] (X : Variety k)
    [CharP X.F p] : (frobenius X.F p).Finite := by
  letI := X.scalars
  have : Algebra.EssFiniteType k X.F := X.genericDimension.1
  exact finiteFrobeniusExtension (RingHom.Finite.of_surjective _ (surjective_frobenius k p))
    X.F (IntermediateField.fg_top k X.F)

theorem geometric [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] (hp : p.Prime)
    {F : Normalized π T} (S : GenericStage F) :
    Transfers p F.totalMap := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := U.scalars
  have : CharP U.F p := charP_of_injective_ringHom (algebraMap k U.F).injective p
  exact (transfer_local p S.a S.stalk).comp
    (transfer_algebraic (finite_function U) S.normal S.projective S.b)
    (preservePrimes S.normal S.b) S.over S.functionField


end BCHM.Session1.Transport
end
