module

public import BCHM.Session4.PatchFinish

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L}

-- @supports bpf:replace
-- @proof bpf:glueProjective | 10208 | research
/-- The two divisor bounds on a common graph and jet separation make
the proper glued scheme projective over the point. -/
theorem glueProjective [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hq : QCartier L) (hj : SourceJets R)
    {A : LocalStart R} (T : LocalReplacement A) (G : Gluing T)
    (hn : IsNormal G.Y) (hp : IsProper G.v) : IsHProjective G.v := by
  exact Patch.finish hx hπ hq hj T G hn hp

end BCHM.BPF
end
