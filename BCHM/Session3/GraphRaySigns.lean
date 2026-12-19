module
public import BCHM.Session3.GraphRay
import BCHM.Session4.RealLength
import BCHM.Session4.ExPullback
import BCHM.Numerical

/-! The signs on the contracted ray suffice to recognize ample
and numerically trivial divisors over the wall. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
  {α : CurveClass X} {D : Divisor X}

theorem ample_on_ray (f : Modification X Y) (hx : IsNormal X.S) (hf : QFactorial X)
    (h : ∀ C : Curve X, C.Vertical f.f → OnRay α C.cls) (hd : 0 < α D) :
    Ample f.f D := by
  have rc := realCartierOfFactorial hf
  have deg (C : Curve X) {t : ℝ} (ht : C.cls = t • α) (A : Divisor X) :
      degree C A = t * α A := by simpa [Curve.cls,rc] using congrFun ht A
  have nn (C : Curve X) (hv : C.Vertical f.f) : 0 ≤ degree C D := by
    obtain ⟨t,ht,he⟩ := h C hv
    rw [deg C he D]
    exact mul_nonneg ht hd.le
  apply (ampleConeCriterion _ f.projective hx _ (rc _)).mpr
  intro β hb hn
  apply lt_of_le_of_ne (cone_nonneg (rc _) nn hb)
  intro hz
  apply hn
  funext A
  have heq : β (α D • A) = β (α A • D) := by
    apply cone_eq (rc _) (rc _) _ hb
    intro C hv
    obtain ⟨t,_,he⟩ := h C hv
    rw [degree_smul hx C (rc _),degree_smul hx C (rc _),deg C he,deg C he]
    ring
  rw [coneSmul hx (rc _) _ hb,coneSmul hx (rc _) _ hb,← hz,mul_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_left hd.ne'

theorem trivial_on_ray (f : Modification X Y) (hf : QFactorial X)
    (h : ∀ C : Curve X, C.Vertical f.f → OnRay α C.cls) (hd : α D = 0) :
    NumEq f.f D 0 := by
  have rc := realCartierOfFactorial hf
  refine ⟨rc _,fun C hv => ?_⟩
  obtain ⟨t,_,he⟩ := h C hv
  simpa [Curve.cls,rc,hd] using congrFun he D

end BCHM.Graphs
end
