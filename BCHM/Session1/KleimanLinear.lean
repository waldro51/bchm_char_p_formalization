module

public import BCHM.Session2.FoundationsSheaf
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Multiplication by the rational function of a linear equivalence.
Adapted from Session 5's DivisorIso, with the multiplication lemma
available to the exposed section map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman.Linear
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {D E : Divisor X} {t : X.F}

theorem multiply (h : Principal (D - E) t) {U : X.S.Opens} {z : X.F}
    (hz : IsSection D U 1 z) : IsSection E U 1 (t*z) := by
  by_cases h0 : z = 0
  · exact .inl (by rw [h0,mul_zero])
  refine (unroundedSectionTest _ _ _ _ (mul_ne_zero h.1 h0)).mpr fun P hp => ?_
  have hP := (unroundedSectionTest _ _ _ _ h0).mp hz P hp
  have he := h.2 P
  rw [Finsupp.sub_apply] at he
  rw [ord,Scheme.ord_mul h.1 h0,Int.cast_add]
  simp only [Nat.cast_one,one_mul,ord] at he hP ⊢
  linarith

variable (hn : IsNormal X.S)

def times (h : Principal (D - E) t) (U : X.S.Opens) (s : space hn D U) : space hn E U :=
  ⟨fun a => t * s.val a,fun a => multiply h (s.property a)⟩

def timesHom (h : Principal (D - E) t) :
    (show X.S.Modules from sheaf hn D) ⟶ sheaf hn E := by
  refine ⟨{ app := fun U => ModuleCat.ofHom ?_, naturality := ?_ }⟩
  · exact {
      toFun := times hn h U.unop
      map_add' := fun s z => Subtype.ext (funext fun a => mul_add t (s.val a) (z.val a))
      map_smul' := fun c s => Subtype.ext (funext fun a => by
        have := a.down
        change t * (X.S.germToFunctionField U.unop c * s.val a) =
          X.S.germToFunctionField U.unop c * (t * s.val a)
        rw [mul_left_comm]) }
  · intro U V i
    ext s
    rfl

theorem equivalent (h : LinEq D E) :
    Nonempty ((show X.S.Modules from sheaf hn D) ≅ sheaf hn E) := by
  obtain ⟨t,ht⟩ := h
  have hi : Principal (E-D) t⁻¹ := by
    refine ⟨inv_ne_zero ht.1,fun P => ?_⟩
    rw [← neg_sub,Finsupp.neg_apply,ht.2,ord,ord,Scheme.ord_inv,Int.cast_neg]
  refine ⟨⟨timesHom hn ht,timesHom hn hi,?_,?_⟩⟩
  · ext U s
    refine Subtype.ext (funext fun a => ?_)
    change t⁻¹ * (t * (show space hn D U from s).val a) = _
    exact inv_mul_cancel_left₀ ht.1 _
  · ext U s
    refine Subtype.ext (funext fun a => ?_)
    change t * (t⁻¹ * (show space hn E U from s).val a) = _
    exact mul_inv_cancel_left₀ ht.1 _

end BCHM.Session1.Kleiman.Linear
end
