module

public import BCHM.Types.NefReduction

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace BCHM.NR
open BCHM.NV
universe u
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
attribute [local instance] Variety.scalars

/-- The common parameter field, allowing even an empty collection of families. -/
def constants (G : ℕ → Polarized π) : IntermediateField k X.F :=
  ⨅ F : Incidence G, F.param.fieldRange.comap F.pt

theorem constants_spec (G : ℕ → Polarized π) : ChainField G (constants G) := by
  intro z
  change z ∈ (↑(⨅ F : Incidence G, F.param.fieldRange.comap F.pt) : Set X.F) ↔ _
  rw [IntermediateField.coe_iInf, Set.mem_iInter]
  rfl

/-- Relative algebraic closedness passes to the common field of constants. -/
theorem ChainField.algebraic_mem {G : ℕ → Polarized π} {L : IntermediateField k X.F}
    (h : ChainField G L) (z : X.F) (hz : IsAlgebraic L z) : z ∈ L := by
  refine (h z).mpr fun F => F.geom _ ?_
  let φ : L →+* F.param.fieldRange :=
    (F.pt.toRingHom.comp (algebraMap L X.F)).codRestrict F.param.fieldRange
      (fun t => (h t.val).mp t.property F)
  exact hz.ringHom_of_comp_eq φ F.pt.toRingHom φ.injective rfl

end BCHM.NR
