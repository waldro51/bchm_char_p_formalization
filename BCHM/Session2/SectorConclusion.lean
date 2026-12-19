module

public import BCHM.Types.Induction
public import BCHM.Types.Comparison
import BCHM.Comparison
import BCHM.Session2.SectorRun
import BCHM.Session2.SectorPositive
import BCHM.Session2.SectorGeneration
import BCHM.Session2.SectorGenerated
import BCHM.Session2.ResolutionSectorReturn

/-! Semiampleness on the compactified sector and descent to the finite chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}

theorem finite [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) : LocalFG B.f.f B.P B.regular := by
  obtain ⟨m,F,o,w,v,R,U,s,hw,ho,hv,hR,tr,hor,u,hu,ha⟩ := run hp dim prior hd hn hr hc B hb h
  have hgen : GeneratedOn U.total (axes U w) := generated hp dim prior hd hn hr hc s hor hR tr
    (fun i hi => varying s hv hu ha i hi C)
  have hm := frobeniusExtension hp s.dlt.1.2.1.1 U.f.f U.f.projective D.affine _ _
    (finishIndex U w) (finishNef s) (gapIndex U w v) (gap_nonneg U w hv)
    (finishAmple s hv hu ha) (generation s hv hgen)
  refine returnFinite B hw ho R U hR tr s.dlt.1.2.1.1 (2*width F w)
    (Nat.mul_pos (by decide) (width_pos s.center)) _ hm ?_
  intro P hP
  simp only [mul_smul,Finsupp.smul_apply,finish_eq U w P hP]

end BCHM.Comparison.Sector
end
