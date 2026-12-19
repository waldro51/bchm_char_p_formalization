module

public import BCHM.Session4.JetDescent
public import BCHM.Session4.DirJetReserve

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {K Δ L : Divisor X}

-- @supports bpf:jets
-- @proof bpf:sourceJets | 10022 | research
/-- The graph comparison transfers the point blowup bounds to the source
blowup. Interpolation with an ample perturbation gives strict ampleness. -/
theorem transferJets [IsAlgClosed k] (h : ReducedSetting π K Δ L)
    (R : Quotient π L) (H : Divisor R.Y) (ha : AmpleCartier R.v H)
    (hb : BaseJets R H) : SourceJets R := by
  intro A hA c hc Z q hq
  obtain ⟨W,b,r,E,hw,hbfin,hE,hr,n₀,hn₀⟩ := jetMultiple h R H ha hb A hA c hc q hq
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨m,hm,hD,G,hG,hamp⟩ := hn₀ n hn
  exact Jets.ample h.2.2.2.1.1.1 h.1 R.point h.2.1.1 hq b hw hbfin hE hr hm hD hG hamp

end BCHM.BPF
end
