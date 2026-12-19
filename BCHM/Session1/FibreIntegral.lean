module
public import BCHM.Session1.FibreWeil
import BCHM.Session1.IntegralChange
import BCHM.Session1.FrameRelations
import BCHM.Session1.Ordinary
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Descend a nonzero rational section from the geometric generic fibre.
For a local equation t, the product of t with the section is integral over
the original stalk. The constant term of its minimal polynomial gives one
section of the same multiple at every horizontal divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Generic
open Session1
variable {k Ω : Type u} [Field k] [Field Ω] {X U : Variety k}
  {T : Variety Ω} {π : X.S ⟶ U.S} {F : Normalized π T}
  {D E : Divisor X} {G H : Divisor T}

private theorem integral_image {A B R L : Type u} [CommRing A] [CommRing B]
    [CommRing R] [Field L] (e : A →+* B) (i : R →+* L) (g : A →+* R) (j : B →+* L)
    (he : e.IsIntegral) (h : i.comp g = j.comp e) (s : B) : i.IsIntegralElem (j s) := by
  let := e.toAlgebra
  let := i.toAlgebra
  exact _root_.IsIntegral.map_of_comp_eq g j h (he s)

lemma GenericStage.integralOn (S : GenericStage F) (y : S.Y.S) {V : X.S.Opens}
    (hy : S.a.f y ∈ V) (z : T.F)
    (hz : ∀ Q : Prime T, F.map Q.val ∈ V → 0 ≤ ord Q z) :
    (F.incl.comp (algebraMap (X.S.presheaf.stalk (S.a.f y)) X.S.functionField)).IsIntegralElem z := by
  obtain ⟨O,hO,hyo,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ S.a.f ⁻¹ᵁ V from hy)
  have ho : Nonempty O := ⟨⟨y,hyo⟩⟩
  have ht : Nonempty (S.b.f ⁻¹ᵁ O) := by
    have hg : S.b.f (genericPoint T.S) = genericPoint S.Y.S :=
      generic_image (i := S.b.i) S.b.generic
    exact ⟨⟨_,show S.b.f (genericPoint T.S) ∈ O from hg.symm ▸
      (genericPoint_specializes y).mem_open O.isOpen hyo⟩⟩
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne F.normal (S.b.f ⁻¹ᵁ O) z (fun Q hQ => by
    apply hz
    rw [Normalized.map,← S.over,Scheme.Hom.comp_apply]
    exact hsub hQ)
  have := S.stalk y
  let g := (S.Y.S.presheaf.germ O y hyo ≫ inv (S.a.f.stalkMap y)).hom
  have := S.integral
  rw [← hs]
  apply integral_image _ _ g (T.S.germToFunctionField (S.b.f ⁻¹ᵁ O)).hom
    (IsIntegralHom.isIntegral_app S.b.f O hO)
  ext b
  have he : S.a.f.stalkMap y (g b) = S.Y.S.presheaf.germ O y hyo b := by
    exact IsIso.inv_hom_id_apply (S.a.f.stalkMap y) _
  obtain ⟨x,hx⟩ := Classical.arbitrary (S.b.f ⁻¹ᵁ O)
  change F.incl (algebraMap _ X.S.functionField (g b)) =
    T.S.germToFunctionField _ (S.b.f.app O b)
  rw [← S.functionField,RingHom.comp_apply,← compatible_stalk (i := S.a.i) S.a.generic, he,
    S.Y.S.algebraMap_germ_eq_germToFunctionField hyo,
    ← S.Y.S.algebraMap_germ_eq_germToFunctionField (x := S.b.f x) (U := O) hx,
    ← T.S.algebraMap_germ_eq_germToFunctionField hx,← S.b.f.germ_stalkMap_apply O x hx,
    compatible_stalk (i := S.b.i) S.b.generic]

lemma GenericStage.above (S : GenericStage F) {x : X.S} (hx : π x = genericPoint U.S) :
    ∃ y : S.Y.S, S.a.f y = x := by
  obtain ⟨w,hw,_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π _ _ hx
  exact ⟨S.square.isoPullback.inv w,by
    rw [← Scheme.Hom.comp_apply,S.square.isoPullback_inv_fst,hw]⟩

lemma GenericStage.integralSection (S : GenericStage F) {x : X.S}
    (hx : π x = genericPoint U.S) (h : F.totalMap.Weil D G)
    {t : X.F} (ht : LocalEquation D x t)
    {z : T.F} (hz : z ≠ 0) (hs : ∀ Q : Prime T, 0 ≤ (ord Q z : ℝ) + G Q) :
    (F.incl.comp (algebraMap (X.S.presheaf.stalk x) X.S.functionField)).IsIntegralElem
      (F.incl t * z) := by
  obtain ⟨y,rfl⟩ := S.above hx
  obtain ⟨V,hv,ht,he⟩ := ht
  apply S.integralOn y hv
  intro Q hQ
  obtain ⟨P,e,hP,hg⟩ := h Q
  have hq := hs Q
  have hp : P.val ∈ V := hP.2.1 ▸ (show F.totalMap.f Q.val ∈ V from hQ)
  rw [hg,he P hp,mul_comm,add_comm,mul_comm] at hq
  unfold ord
  rw [Scheme.ord_mul ((map_ne_zero _).mpr ht) hz]
  change 0 ≤ ord Q (F.totalMap.i t) + ord Q z
  rw [hP.2.2 _ ht]
  exact_mod_cast hq

private lemma integral_unscale {R K L : Type u} [CommRing R] [Field K] [Field L]
    (j : R →+* K) (i : K →+* L) {t : K} (ht : t ≠ 0) {z : L}
    (hz : (i.comp j).IsIntegralElem (i t * z)) : i.IsIntegralElem z := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := (i.comp j).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have hi : _root_.IsIntegral R (i t * z) := hz
  have hv : _root_.IsIntegral K (i t * z) := hi.tower_top
  have hh : _root_.IsIntegral K (i t⁻¹) := isIntegral_algebraMap
  have h := hh.mul hv
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] at h

private lemma norm_regular {R K L : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    {t : K} (ht : t ≠ 0) {z : L} (hz : _root_.IsIntegral K z)
    (hi : ((algebraMap K L).comp (algebraMap R K)).IsIntegralElem (algebraMap K L t * z)) :
    ∃ a : R, algebraMap R K a = (minpoly K z).coeff 0 * t ^ (minpoly K z).natDegree := by
  let := Algebra.compHom L (algebraMap R K)
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have hz' : _root_.IsIntegral R (t • z) := by rw [Algebra.smul_def]; exact hi
  refine ⟨(minpoly R (t • z)).coeff 0,?_⟩
  rw [← Polynomial.coeff_map,← minpoly.isIntegrallyClosed_eq_field_fractions' K hz',
    IsIntegrallyClosed.minpoly_smul ht hz,Polynomial.coeff_scaleRoots,Nat.sub_zero]

theorem GenericStage.sectionDown (S : GenericStage F) (hx : IsNormal X.S)
    (hc : Contraction π) (hd : Cartier D) (h : F.totalMap.Weil D G)
    {z : T.F} (hz : z ≠ 0) (hs : ∀ Q : Prime T, 0 ≤ (ord Q z : ℝ) + G Q) :
    ∃ (m : ℕ) (w : X.F), 0 < m ∧ w ≠ 0 ∧ ∀ P : Prime X,
      π P.val = π (genericPoint X.S) → 0 ≤ (ord P w : ℝ) + m * D P := by
  have : Surjective π := ⟨hc.2.2.1⟩
  have hg := ((tfae_isDominant_of_isIntegral π).out 1 2).mp (inferInstance : IsDominant π)
  let := F.incl.toAlgebra
  have hi : _root_.IsIntegral X.S.functionField z := by
    obtain ⟨t,ht⟩ := frames_of_cartier hd (genericPoint X.S)
    have he := S.integralSection hg h ht hz hs
    obtain ⟨V,_,ht,_⟩ := ht
    exact integral_unscale _ _ ht he
  let p := minpoly X.S.functionField z
  refine ⟨p.natDegree,p.coeff 0,minpoly.natDegree_pos hi,minpoly.coeff_zero_ne_zero hi hz,
    fun P hp => ?_⟩
  obtain ⟨t,ht⟩ := frames_of_cartier hd P.val
  have he := S.integralSection (hp.trans hg) h ht hz hs
  obtain ⟨V,hv,ht,hP⟩ := ht
  have := primeStalkDVR hx P
  have hreg := norm_regular (R := X.S.presheaf.stalk P.val) ht hi he
  have hn := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) _).mp hreg
  rw [Scheme.ord_mul (minpoly.coeff_zero_ne_zero hi hz) (pow_ne_zero _ ht),
    Scheme.ord_pow] at hn
  rw [hP P hv,ord,ord]
  exact_mod_cast hn

end BCHM.Generic
end
