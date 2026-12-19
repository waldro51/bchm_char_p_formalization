module

public import BCHM.Session2.WallScale
import BCHM.Session2.WallField
import BCHM.Session2.PencilFrame
import BCHM.Session2.Sections
import BCHM.Comparison

/-! Coordinates of an interior prime on the compactification of its transverse line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {i : Fin r} {R : FanModel F W} {p : Modification R.Y X} {G : Cut C}

theorem twistIndex (hg : G.Valid) (F : Fan r) (i : Fin r) :
    QCartier (twist G F i) := by
  obtain ⟨d,hd,hD⟩ := hg.2.1
  obtain ⟨g,hg,hG⟩ := hg.2.2.2.1
  refine ⟨d*g,Nat.mul_pos hd hg,?_⟩
  rw [twist,smul_sub,smul_comm (d*g),smul_comm (d*g),mul_smul,mul_smul,
    smul_comm d g G.H,sub_eq_add_neg]
  apply cartierAdd (cartierNat (cartierNat hD _) _)
  simpa using cartierInt (cartierNat (cartierNat hG d) (F.v i.castSucc).1) (-1)

theorem coordinates (hg : G.Valid) (T : Joint C R p i) (ν : Normalization (R.E i.castSucc) Y) :
    Nonempty (Coordinates G T ν) := by
  obtain ⟨U⟩ := compactification G.normal _ (twistIndex hg F i)
  obtain ⟨L⟩ := rootExists G T ν
  obtain ⟨e,he,hc⟩ := L.field U
  obtain ⟨H,hH⟩ := PencilExpansion.restrictBundle U G.normal hg.2.1
  exact ⟨⟨L,U,H,hH,e,he,hc⟩⟩

end BCHM.Comparison.WallChart.Joint
end
