module
public import BCHM.Session3.GMainThreshold
import BCHM.Session4.ExPullback
import BCHM.Session5.Twists
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith

/-! At a rational scaling wall a multiple of the adjoint descends.
Indeed the ratio is rational on any curve generating the zero ray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

/-- The wall class is rational since it vanishes on a ray containing
a curve, where the unscaled adjoint has strictly negative degree. -/
theorem rational_wall_class (hx : IsNormal X.S) (hf : QFactorial X)
    {D C : Divisor X} (hd : RationalDiv D) (hc : RationalDiv C) {u : ℝ}
    (α : CurveClass X) (hwall : α (D+u • C) = 0) (Z : Curve X) (hz : OnRay α Z.cls)
    (hneg : 0 < -degree Z D) :
    QCartier (D+u • C) := by
  obtain ⟨t,_,ht⟩ := hz
  have rc := realCartierOfFactorial hf
  have hzero : degree Z (D+u • C) = 0 := by
    simpa [Curve.cls,rc,hwall] using congrFun ht (D+u • C)
  rw [linearDegree hx Z _ _ _ (rc _) (rc _)] at hzero
  have hne : degree Z C ≠ 0 := by intro e; rw [e,mul_zero] at hzero; linarith
  obtain ⟨d,hD⟩ := ratDegree hx hf hd Z
  obtain ⟨c,hC⟩ := ratDegree hx hf hc Z
  have hu : u = (((-d)/c:ℚ) : ℝ) := by
    rw [Rat.cast_div,Rat.cast_neg,← hC,← hD,eq_div_iff hne]
    linarith
  rw [hu]
  apply qcOfRat hf
  apply ratAdd hd
  intro P
  obtain ⟨q,hq⟩ := hc P
  exact ⟨(-d/c)*q,by rw [Rat.cast_mul,Finsupp.smul_apply,smul_eq_mul,hq]⟩

theorem descended_wall_class (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} (hd : Descends a.f D) : ∃ G, RCartier G ∧ PullsTo a G D := by
  obtain ⟨m,hm,h⟩ := hd
  have ht : BaseTwist (a.f ≫ 𝟙 W.S) (m • D) := by simpa only [Category.comp_id] using h
  obtain ⟨G,hG,hg⟩ := downTwist a hw hx ht
  have hp := Session4.pullsSmul a hg (m : ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at hp
  exact ⟨_,Session1.realSmul (Session1.realCartier hG.1) _,hp⟩

end BCHM.Graphs
end
