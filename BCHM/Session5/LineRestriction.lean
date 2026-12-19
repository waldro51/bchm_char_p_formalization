module

public import BCHM.Session5.LineFrame
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.FieldSimp

/-! Transition functions of pulled-back local generators compute Cartier restriction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Classical
universe u
namespace BCHM.NR.Line
open Foundations.Rational
variable {k : Type u} [Field k] {X Y : Variety k} {D : Divisor X} {E : Divisor Y}
  {hx : IsNormal X.S} {hy : IsNormal Y.S} {f : Y.S ⟶ X.S}

structure Transport (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (f : Y.S ⟶ X.S) (D : Divisor X) (E : Divisor Y) where
  app : ∀ U : X.S.Opens, space hx D U → space hy E (f ⁻¹ᵁ U)
  gen : ∀ {U : X.S.Opens} {t : X.F} (h : EquationOn D U t),
    Spans (app U (frame hx D h.1 h.2))
  res : ∀ {U V : X.S.Opens} (h : V ≤ U) (s : space hx D U),
    app V (restrict hx D h s) = restrict hy E (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from
      fun _ h' => h h') (app U s)
  smul : ∀ (U : X.S.Opens) (c : Γ(X.S,U)) (s : space hx D U),
    app U (c • s) = f.app U c • app U s

variable (F : Transport hx hy f D E)

private theorem transition {U V : X.S.Opens} {t a : X.F}
    (hE : Cartier E) (ht : EquationOn D U t) (ha : EquationOn D V a)
    (hu : Nonempty (f ⁻¹ᵁ U)) (hv : Nonempty (f ⁻¹ᵁ V)) :
    RestrictsFunction f (a/t) ((F.app U (frame hx D ht.1 ht.2)).val ⟨hu⟩ /
      (F.app V (frame hx D ha.1 ha.2)).val ⟨hv⟩) := by
  let W := U ⊓ V
  let η := genericPoint Y.S
  have hη : f η ∈ W := ⟨generic hu,generic hv⟩
  have hw : Nonempty W := ⟨⟨_,hη⟩⟩
  have hf : Nonempty (f ⁻¹ᵁ W) := ⟨⟨η,hη⟩⟩
  let u : space hx D U := frame hx D ht.1 ht.2
  let v : space hx D V := frame hx D ha.1 ha.2
  obtain ⟨c,hc⟩ := (Foundations.Rational.trivial hx D ha.1 ha.2 W inf_le_right).surjective
    (restrict hx D (show W ≤ U from inf_le_left) u)
  change c • restrict hx D (show W ≤ V from inf_le_right) v =
    restrict hx D (show W ≤ U from inf_le_left) u at hc
  have eq : X.S.germToFunctionField W c * a⁻¹ = t⁻¹ :=
    congrArg (fun z : space hx D W => z.val ⟨hw⟩) hc
  have he : X.S.germToFunctionField W c = a/t := by
    have e := (div_eq_iff ha.1).mp (show X.S.germToFunctionField W c / a = t⁻¹ from eq)
    rw [e,mul_comm,div_eq_mul_inv]
  have h := congrArg (F.app W) hc
  rw [F.smul,F.res,F.res] at h
  have h' : Y.S.germToFunctionField (f ⁻¹ᵁ W) (f.app W c) * (F.app V v).val ⟨hv⟩ =
      (F.app U u).val ⟨hu⟩ := congrArg (fun z : space hy E (f ⁻¹ᵁ W) => z.val ⟨hf⟩) h
  have hn : (F.app V v).val ⟨hv⟩ ≠ 0 := by
    intro hz
    have hne := (equation hE hv _ (F.gen ha)).1
    exact hne (by change ((F.app V v).val ⟨hv⟩)⁻¹ = 0;rw [hz,inv_zero])
  refine ⟨X.S.presheaf.germ W _ hη c, (X.S.algebraMap_germ_eq_germToFunctionField hη c).trans he,?_⟩
  exact (f.germ_stalkMap_apply W η hη c).trans ((eq_div_iff hn).mpr h')

theorem Transport.restricts (F : Transport hx hy f D E) (hd : Cartier D) (he : Cartier E) :
    RestrictsCartier f D E := by
  obtain ⟨U,t,hη,ht⟩ := hd (f (genericPoint Y.S))
  have hu : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_,hη⟩⟩
  let s := (F.app U (frame hx D ht.1 ht.2)).val ⟨hu⟩
  have hs : s⁻¹ ≠ 0 := (equation he hu _ (F.gen ht)).1
  refine ⟨hd,he,t,s⁻¹,⟨U,hη,ht⟩,hs,fun P => ?_⟩
  obtain ⟨V,a,hP,ha⟩ := hd (f P.val)
  have hv : Nonempty (f ⁻¹ᵁ V) := ⟨⟨P.val,hP⟩⟩
  let z := (F.app V (frame hx D ha.1 ha.2)).val ⟨hv⟩
  have hz : EquationOn E (f ⁻¹ᵁ V) z⁻¹ := equation he hv _ (F.gen ha)
  have hs' : s ≠ 0 := fun h => hs (by rw [h,inv_zero])
  refine ⟨a,s/z,⟨V,hP,ha⟩,transition F he ht ha hu hv,
    div_ne_zero hs' (fun h => hz.1 (by rw [h,inv_zero])),?_⟩
  rw [div_eq_mul_inv,inv_mul_cancel_left₀ hs']
  exact hz.2 P hP

end BCHM.NR.Line
end
