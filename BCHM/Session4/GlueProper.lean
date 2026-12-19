module

public import BCHM.Session4.GlueAgreement
public import BCHM.Session4.GlueSpan

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L}

-- @supports bpf:replace
-- @proof bpf:glueProper | 10174 | hard
/-- Gluing to the complement of the old fibre gives a proper normal
scheme by matching specializations using properness of both local models. -/
theorem glueProper (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    {A : LocalStart R} (T : LocalReplacement A) :
    ∃ G : Gluing T, IsNormal G.Y ∧ IsProper G.v := by
  exact Patch.glueOver hx hπ T (Patch.agreement T)

end BCHM.BPF
end
