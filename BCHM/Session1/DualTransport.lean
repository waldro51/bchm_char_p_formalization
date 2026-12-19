module

public import BCHM.Session1.DualTarget
import BCHM.Session1.ChartClearing
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.IntermediateField.Basic

/-! Transport of the constant span and of the normalized orders of
rational frames through the square of finite projections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


open BB.Line
attribute [local instance] Variety.scalars
variable {L : Type u} [Field L] [Algebra k L] {Y T : Variety L}

theorem integral_of_canonical {K : Divisor X} (hK : IsCanonical K) : IntegralDiv K := by
  obtain ⟨_,_,_,_,h⟩ := hK
  intro Q
  obtain ⟨n,hn,_⟩ := h Q
  exact ⟨n,hn⟩

namespace Change
variable (a : Change X Y) (r : Projection X P) (C : Extension P T) (s : Projection Y T)

theorem new_span (h : s.f ≫ C.f = a.f ≫ r.f) (hg : r.Generated) : s.Generated := by
  letI := r.i.toAlgebra
  letI := s.i.toAlgebra
  have : Module.Finite T.F Y.F := s.generic.finite s.finite
  let B := integralClosure L Y.F
  let A := Algebra.adjoin T.F (B : Set Y.F)
  have ha : IsField A := isField_of_isIntegral_of_isField' (Field.toIsField T.F)
  let S := (A.toIntermediateField' ha).toSubfield
  have he : A.toSubmodule = Submodule.span T.F {z : Y.F | _root_.IsIntegral L z} := by
    unfold A
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun m : Submonoid Y.F => Submodule.span T.F (m : Set Y.F))
      (Submonoid.closure_eq B.toSubmonoid)
  have hl (z : L) : algebraMap L Y.F z ∈ S := by
    change algebraMap L Y.F z ∈ A
    exact Algebra.subset_adjoin (B.algebraMap_mem z)
  have hi (x : X.F) : a.i x ∈ S := by
    change a.i x ∈ A
    change Submodule.span P.F {x : X.F | _root_.IsIntegral k x} = ⊤ at hg
    have hx : x ∈ Submodule.span P.F {x : X.F | _root_.IsIntegral k x} := by rw [hg]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (show a.i x ∈ B from a.constant_integral x hx)
    | zero => rw [map_zero]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
    | smul z x _ hx =>
      change a.i (r.i z*x) ∈ A
      rw [map_mul,← a.fields r C s h]
      exact A.mul_mem (A.algebraMap_mem (C.i z)) hx
  change Submodule.span T.F {x : Y.F | _root_.IsIntegral L x} = ⊤
  rw [← he]
  exact top_unique fun z _ => a.generates S hl hi z

theorem orders (h : s.f ≫ C.f = a.f ≫ r.f) {D : Divisor X} {E : Divisor Y}
    {K : Divisor P} {J : Divisor T} {b : X.F}
    (hK : IntegralDiv K) (he : ExtendedFrames C.f C.i K J)
    (hd : r.Relates K D b) (he' : s.Relates J E (a.i b))
    (Q : Prime Y) (W : Prime X) (e : ℕ) (hq : a.f Q.val = W.val)
    (ho : ∀ z : X.F, z ≠ 0 → ord Q (a.i z) = (e : ℤ)*ord W z) :
    E Q = (e : ℝ) * D W := by
  obtain ⟨u,hu,ht⟩ := frame (normal_smooth r.smooth) hK (r.image W)
  have hq' : C.f (s.image Q).val = (r.image W).val := by
    change (s.f ≫ C.f) Q.val = r.f W.val
    rw [h,Scheme.Hom.comp_apply,hq]
  have hloc : LocalEquation K (C.f (s.image Q).val) u := by
    rw [hq']
    exact eqn_at_prime hu ht
  obtain ⟨V,hV,hu',heq⟩ := he _ _ hloc
  rw [he'.2 Q _ hu' (heq (s.image Q) hV),a.fields r C s h,
    ← map_mul,ho _ (mul_ne_zero ((map_ne_zero r.i).mpr hu) hd.1),
    hd.2 W u hu ht,Int.cast_mul,Int.cast_natCast]

end Change

end BCHM.Session1.Duality
end
