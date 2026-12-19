module

public import BCHM.Session4.NormalSection
public import BCHM.Session4.ClearLine
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.NormalCoefficients
variable {X Z : Scheme.{u}} [IsIntegral Z]
    {f : X ⟶ Z} [IsProper f] [IsIntegral X]

theorem localWeight (hs : Function.Surjective f) (hz : IsNormal Z)
    (x : X) (u : Z.presheaf.stalk (f x)) (hu : IsUnit u)
    (s t : X.presheaf.stalk x) (n d : ℕ)
    (he : s = f.stalkMap x u ^ n * t) (ht : (f.stalkMap x).hom.IsIntegralElem t) :
    letI := (f.stalkMap x).hom.toAlgebra
    weight d (minpoly (Z.presheaf.stalk (f x)) s) =
      u^(n*d) * weight d (minpoly (Z.presheaf.stalk (f x)) t) := by
  let R := Z.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  letI := (f.stalkMap x).hom.toAlgebra
  haveI : IsIntegrallyClosed R := hz.stalk_normal _
  have : Module.IsTorsionFree R S := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro a b hab
    obtain ⟨i,hi⟩ := fieldMap f hs
    apply IsFractionRing.injective R Z.functionField
    apply i.injective
    rw [← hi,← hi]
    exact congrArg (algebraMap S X.functionField) hab
  have e : s = (u^n) • t := by
    rw [he,Algebra.smul_def,map_pow]
    rfl
  have ht' : _root_.IsIntegral R t := ht
  rw [e,IsIntegrallyClosed.minpoly_smul (hu.pow n).ne_zero ht',weight_scale,pow_mul]

set_option backward.isDefEq.respectTransparency false in
theorem generator (hs : Function.Surjective f) (hz : IsNormal Z)
    (P : Line Z) (O : Z.Opens) {n : ℕ} (hn : 0 < n)
    (h : Generates P f n (f ⁻¹ᵁ O)) (y : Z) (hy : y ∈ O) :
    ∃ m : ℕ, 0 < m ∧ P.generator (𝟙 Z) m O y := by
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨s,hg,i,hi,hu⟩ := h x hy
  let V (l : P.I) := O ⊓ P.V l
  let a (l : P.I) : Γ(X,f ⁻¹ᵁ V l) := s l
  letI := (f.stalkMap x).hom.toAlgebra
  have hi' : f x ∈ V i := hi
  have hint : _root_.IsIntegral (Z.presheaf.stalk (f x))
      (X.presheaf.germ (f ⁻¹ᵁ V i) x hi' (a i)) := integralGerm f (V i) (a i) x hi'
  obtain ⟨d,hd,hunit⟩ :=
    unitWeight _ (minpoly.monic hint) _ hu (minpoly.aeval _ _)
  choose t ht using fun j => descendCoefficient f hs hz (V j) (a j) d
  refine ⟨n*d,Nat.mul_pos hn hd,t,fun j l y hy hj hl => ?_,i,hi',?_⟩
  · obtain ⟨w,rfl⟩ := hs y
    let u := Z.presheaf.germ (P.V j ⊓ P.V l) (f w) ⟨hj,hl⟩ (P.u j l).val
    have hunit' : IsUnit u := (P.u j l).isUnit.map
      (Z.presheaf.germ (P.V j ⊓ P.V l) (f w) ⟨hj,hl⟩).hom
    change Z.presheaf.germ (V j) (f w) ⟨hy,hj⟩ (t j) =
      Scheme.Hom.stalkMap (𝟙 Z) (f w) u ^ (n*d) * Z.presheaf.germ (V l) (f w) ⟨hy,hl⟩ (t l)
    rw [ht j w ⟨hy,hj⟩,ht l w ⟨hy,hl⟩,Scheme.Hom.stalkMap_id]
    exact localWeight hs hz w u hunit' _ _ n d (hg j l w hy hj hl)
      (integralGerm f (V l) (a l) w ⟨hy,hl⟩)
  · change IsUnit (Z.presheaf.germ (V i) (f x) hi' (t i))
    rw [ht i x hi']
    exact (isUnit_map_iff (f.stalkMap x).hom _).mp hunit

end BCHM.BPF.NormalCoefficients
end
