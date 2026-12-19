module

public import BCHM.Session5.MovFieldPoint
public import BCHM.Intersection
import BCHM.Session5.MovField
import BCHM.Session1.JetLength

/-! The two endpoints may be chosen successively. The second
specialization preserves independence over the first countable
residue image for every prescribed finite system. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
open Session1.Loss
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {K : Subfield k} {L : IntermediateField K X.F}

namespace At
variable {x y : X.S}

lemma regular_nonzero {u : X.F} (hu : u ≠ 0) :
    VeryGeneral X (fun x => ∀ a : X.S.presheaf.stalk x, incl X x a = u → IsUnit a) := by
  obtain ⟨U,hU,s,hs⟩ := X.S.presheaf.exists_germ_eq (x := genericPoint X.S) (u⁻¹)
  have : Nonempty U := ⟨⟨_,hU⟩⟩
  refine (VeryGeneral.ofOpen U ⟨_,hU⟩).imp fun x hx a ha => ?_
  let b := X.S.presheaf.germ _ _ hx s
  have hb : incl X x b = u⁻¹ := (X.S.algebraMap_germ_eq_germToFunctionField hx s).trans hs
  have hi : Function.Injective (incl X x) :=
    IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
  have he : a * b = 1 := hi (by rw [map_mul,ha,hb,map_one,mul_inv_cancel₀ hu])
  exact isUnit_of_mul_isUnit_left (he.symm ▸ isUnit_one)

lemma noRelation {ι : Type u} [Fintype ι] (A : At L x)
    (v : ι → L) (hv : LinearIndependent k fun i => (v i).val) (c : ι → L) :
    VeryGeneral X fun y => ∀ B : At L y,
      (∑ i, A.value (c i) * B.value (v i)) = 0 → ∀ i, c i = 0 := by
  by_cases he : (∑ i, A.value (c i) • (v i).val) = 0
  · have hz := Fintype.linearIndependent_iff.mp hv _ he
    exact (VeryGeneral.ofOpen ⊤ ⟨genericPoint X.S,trivial⟩).imp fun _ _ _ _ i =>
      A.value.injective ((hz i).trans (map_zero _).symm)
  refine (regular_nonzero he).imp fun y ha B h => ?_
  have ht := (ha _ (B.evaluate _ v)).map B.spec
  rw [B.evaluate_spec,h] at ht
  exact (not_isUnit_zero ht).elim

lemma independent [Countable L] {ι : Type u} [Fintype ι]
    (v : ι → L) (hv : LinearIndependent k fun i => (v i).val) (x : X.S) :
    VeryGeneral X fun y => ∀ (A : At L x) (B : At L y), Independent A.value B.value v := by
  by_cases ha : Nonempty (At L x)
  · obtain ⟨A⟩ := ha
    refine (VeryGeneral.ofCountable _ (noRelation A v hv)).imp fun y hy A' B c hc =>
      hy c B ?_
    convert hc using 2
    rw [A.unique A']
  exact (VeryGeneral.ofOpen ⊤ ⟨genericPoint X.S,trivial⟩).imp fun _ _ A => (ha ⟨A⟩).elim

end At

open Session1

lemma basisOfSections {T : Variety k} (a : Modification T X) (ht : IsNormal T.S) (D : Divisor T) :
    ∃ v : ULift.{u} (Fin (hZero D)) → X.F, LinearIndependent k v ∧
      ∀ c : ULift.{u} (Fin (hZero D)) → k, IsSection D ⊤ 1 (a.pull (∑ i, c i • v i)) := by
  let U := Submodule.span k {z : T.F | IsSection D ⊤ 1 z}
  let e : X.F ≃ₐ[k] T.F := AlgEquiv.ofCommutes a.pull
    (NR.fieldCompatibility a.projective.2 a.generic)
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank
    (R := k) (M := U) (le_refl (Module.finrank k U))
  let f (i : ULift.{u} (Fin (hZero D))) := (v i.down).val
  have hi : LinearIndependent k f :=
    (hv.comp _ (Equiv.ulift.injective)).map' U.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨e.symm ∘ f,hi.map' e.symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.symm.injective),fun c => section_span_mem ht D _ ?_⟩
  change e (∑ i, c i • e.symm (f i)) ∈ U
  simp only [map_sum,map_smul,AlgEquiv.apply_symm_apply]
  exact U.sum_mem fun i _ => U.smul_mem _ (v i.down).property

end BCHM.NV.FieldJet
end

