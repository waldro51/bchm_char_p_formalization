module

public import BCHM.BasePointFreeStages
public import BCHM.Session4.Factor
public import BCHM.Session4.Mobile
public import BCHM.Session4.QuotientFrame
import BCHM.Session5.Relative
import BCHM.Session5.Vertices
import BCHM.Session5.MovNef
import BCHM.Session1.Linear
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
  {π : X.S ⟶ U.S} {K Δ M C : Divisor X} {p : ℕ} [CharP k p]

theorem steinOfSemi (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hq : QCartier M) (hs : SemiampleQ π M) :
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S), Stein π M f := by
  obtain ⟨Y,f,q,m,H,hf,hq',he,hm,hH,hres⟩ := semiFactor hx hπ hq hs
  let P := (m : ℝ)⁻¹ • H
  have hm' : m • P = H := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne') _
  have hpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨Y,f,hf,q,P,hq',he,⟨m,hm,by rw [hm']; exact hH.1⟩,
    ampleScale (ampleOfCartier hH) (inv_pos.mpr hpos),m,m • M,hm,?_,
    1,one_ne_zero,fun Q => by simp [ord]⟩
  rwa [hm']

end BCHM.BPF.Face
end
