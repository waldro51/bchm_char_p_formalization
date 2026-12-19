module

public import BCHM.Session2.FoundationsGeneric
public import BCHM.Session1.KleimanPicard
import BCHM.Session1.KleimanLinear
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import Mathlib.Tactic.Ring

/-!
# Restricting rational invertible sheaves along a dominant preimmersion

The source and target may be varieties over different fields. The
transition functions in rational frames transport by the map of function
fields and their orders agree at the corresponding height-one primes.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.RingedSpace (pullbackUnit pullbackUnit_restrict pullbackUnit_smul)
open Stacks.Picard Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Foundations.FlatFamily
open Rational Session1.Kleiman Session1.KleimanFrames
variable {k K : Type u} [Field k] [Field K] {X U : Variety k} {Y : Variety K}
    {hx : IsNormal X.S} {hy : IsNormal Y.S} {D : Divisor X} {E F : Divisor Y}
    {i : Y.S ⟶ X.S}

theorem dominant {π : X.S ⟶ U.S} {C : Variety U.F} {j : C.S ⟶ X.S} [IsDominant π]
    (hs : IsPullback j C.toSpec π (U.S.fromSpecStalk (genericPoint U.S))) : IsDominant j := by
  obtain ⟨x,hx,_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π
    (genericPoint U.S) (genericPoint X.S) (map_genericPoint_of_isDominant π)
  have e : j (hs.isoPullback.inv x) = genericPoint X.S := by
    rw [← Scheme.Hom.comp_apply, hs.isoPullback_inv_fst]; exact hx
  apply ((tfae_isDominant_of_isIntegral j).out 1 2).mpr
  have h := (genericPoint_specializes (hs.isoPullback.inv x)).map j.continuous
  rw [e] at h
  exact (h.antisymm (genericPoint_specializes _)).eq

theorem pulled (hx : IsNormal X.S) (hy : IsNormal Y.S) (i : Y.S ⟶ X.S)
    (D : Divisor X) (hd : Cartier D) :
    ∃ F : Divisor Y, Cartier F ∧
      Nonempty ((Scheme.Modules.pullback i).obj (sheaf hx D) ≅ sheaf hy F) := by
  let A : integral X := ⟨D,hd⟩
  obtain ⟨G,h⟩ := represented hy (schemePullbackClass i (pic hx A))
  refine ⟨G.val,G.property,?_⟩
  have e := (pullbackClass_classOf i.toLRSHom.toShHom (sheaf hx D)
    (invertible hx D hd)).symm.trans h.symm
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mp e

variable (e : (Scheme.Modules.pullback i).obj (sheaf hx D) ≅ sheaf hy F)

private def pullApp (W : X.S.Opens) (s : space hx D W) : space hy F (i ⁻¹ᵁ W) :=
  e.hom.val.app (op (i ⁻¹ᵁ W)) (pullbackUnit i.toLRSHom.toShHom (sheaf hx D) (op W) s)

private theorem pullsFrame (hd : Cartier D) {W : X.S.Opens} {t : X.F} (h : EquationOn D W t) :
    Spans (pullApp e W (frame hx D h.1 h.2)) := by
  let z : Stacks.SheafOfModules.GeneratorSections X.S.toRingedSpace (sheaf hx D) W :=
    ⟨frame hx D h.1 h.2,Rational.trivial hx D h.1 h.2⟩
  exact spans_of_iso e (Stacks.SheafOfModules.pullbackGenerator i (sheaf hx D)
    (invertible hx D hd) W z)

private theorem pullRes {V W : X.S.Opens} (h : V ≤ W) (s : space hx D W) :
    pullApp e V (restrict hx D h s) =
      restrict hy F (show i ⁻¹ᵁ V ≤ i ⁻¹ᵁ W from fun _ h' => h h') (pullApp e W s) := by
  have h' : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ W := fun _ h' => h h'
  exact (congrArg (e.hom.val.app (op (i ⁻¹ᵁ V)))
    (pullbackUnit_restrict i.toLRSHom.toShHom (sheaf hx D) (homOfLE h).op s).symm).trans
    (natural e.hom h' _)

private theorem pullSmul (W : X.S.Opens) (c : Γ(X.S,W)) (s : space hx D W) :
    pullApp e W (c • s) = i.app W c • pullApp e W s :=
  (congrArg (e.hom.val.app (op (i ⁻¹ᵁ W)))
    (pullbackUnit_smul i.toLRSHom.toShHom (sheaf hx D) (op W) c s)).trans
    (Scheme.Modules.Hom.app_smul e.hom _ _)

variable [IsDominant i] [IsPreimmersion i]

private theorem transport {W : X.S.Opens} [Nonempty W] [Nonempty (i ⁻¹ᵁ W)] (s : Γ(X.S,W)) :
    dominantFunctionFieldMap i (X.S.germToFunctionField W s) =
      Y.S.germToFunctionField _ (i.app W s) := by
  obtain ⟨y,hy⟩ := Classical.arbitrary (i ⁻¹ᵁ W)
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (x := i y) (U := W) hy,
    ← Y.S.algebraMap_germ_eq_germToFunctionField hy,← i.germ_stalkMap_apply W y hy,
    dominantFunctionFieldMap_algebraMap]

private theorem transition {V W : X.S.Opens} {t a : X.F}
    (ht : EquationOn D V t) (ha : EquationOn D W a)
    (hv : Nonempty (i ⁻¹ᵁ V)) (hw : Nonempty (i ⁻¹ᵁ W)) :
    dominantFunctionFieldMap i (a/t) * (pullApp e W (frame hx D ha.1 ha.2)).val ⟨hw⟩ =
      (pullApp e V (frame hx D ht.1 ht.2)).val ⟨hv⟩ := by
  let O := V ⊓ W
  have h₁ (A : Y.S.Opens) (h : Nonempty A) : genericPoint Y.S ∈ A := by
    obtain ⟨x,hx⟩ := Classical.arbitrary A
    exact (genericPoint_specializes x).mem_open A.isOpen hx
  have hη : i (genericPoint Y.S) ∈ O := ⟨h₁ _ hv,h₁ _ hw⟩
  have ho : Nonempty O := ⟨⟨_,hη⟩⟩
  have hf : Nonempty (i ⁻¹ᵁ O) := ⟨⟨_,hη⟩⟩
  let u := frame hx D ht.1 ht.2
  let v := frame hx D ha.1 ha.2
  obtain ⟨c,hc⟩ := (Rational.trivial hx D ha.1 ha.2 O inf_le_right).surjective
    (restrict hx D (show O ≤ V from inf_le_left) u)
  change c • restrict hx D (show O ≤ W from inf_le_right) v =
    restrict hx D (show O ≤ V from inf_le_left) u at hc
  have eq : X.S.germToFunctionField O c * a⁻¹ = t⁻¹ :=
    congrArg (fun z : space hx D O => z.val ⟨ho⟩) hc
  have he : X.S.germToFunctionField O c = a/t := by
    have g := (div_eq_iff ha.1).mp (show X.S.germToFunctionField O c / a = t⁻¹ from eq)
    rw [g,mul_comm,div_eq_mul_inv]
  have h := congrArg (pullApp e O) hc
  rw [pullSmul, pullRes e (show O ≤ W from inf_le_right) v,
    pullRes e (show O ≤ V from inf_le_left) u] at h
  rw [← he,transport]
  exact congrArg (fun z : space hy F (i ⁻¹ᵁ O) => z.val ⟨hf⟩) h

include e in
private theorem traced (hd : Cartier D) (hf : Cartier F)
    (ht : ∀ P : Prime Y, E P = D (Localization.primeImage i P)) : LinEq F E := by
  obtain ⟨V,t,hη,hv⟩ := hd (i (genericPoint Y.S))
  have hu : Nonempty (i ⁻¹ᵁ V) := ⟨⟨_,hη⟩⟩
  let s := (pullApp e V (frame hx D hv.1 hv.2)).val ⟨hu⟩
  have hs : s⁻¹ ≠ 0 := (equation hf hu _ (pullsFrame e hd hv)).1
  let g := dominantFunctionFieldMap i
  have hg : g t ≠ 0 := (map_ne_zero_iff _ g.injective).mpr hv.1
  have hs' : s ≠ 0 := fun h => hs (by rw [h,inv_zero])
  refine ⟨(g t * s)⁻¹,inv_ne_zero (mul_ne_zero hg hs'),fun P => ?_⟩
  obtain ⟨W,a,hP,hw⟩ := hd (i P.val)
  have hw' : Nonempty (i ⁻¹ᵁ W) := ⟨⟨P.val,hP⟩⟩
  let z := (pullApp e W (frame hx D hw.1 hw.2)).val ⟨hw'⟩
  have hz : EquationOn F (i ⁻¹ᵁ W) z⁻¹ := equation hf hw' _ (pullsFrame e hd hw)
  have ha : g a ≠ 0 := (map_ne_zero_iff _ g.injective).mpr hw.1
  have he : g a * z = g t * s := by
    rw [← show g (a/t) * z = s from transition e hv hw hu hw',map_div₀,
      ← mul_assoc,mul_div_cancel₀ _ hg]
  have hz' : z ≠ 0 := fun h => hz.1 (by rw [h,inv_zero])
  rw [Finsupp.sub_apply,hz.2 P hP,ht P,hw.2 (Localization.primeImage i P) hP,
    ← Localization.order_preserved i P a,← he]
  change (Scheme.ord z⁻¹ P.val : ℝ) - Scheme.ord (g a) P.val =
    Scheme.ord (g a * z)⁻¹ P.val
  rw [Scheme.ord_inv,Scheme.ord_inv,Scheme.ord_mul ha hz']
  push_cast
  ring

theorem trace_iso (hx : IsNormal X.S) (hy : IsNormal Y.S) (hd : Cartier D)
    (ht : ∀ P : Prime Y, E P = D (Localization.primeImage i P)) :
    Nonempty ((Scheme.Modules.pullback i).obj (sheaf hx D) ≅ sheaf hy E) := by
  obtain ⟨F,hF,⟨e⟩⟩ := pulled hx hy i D hd
  obtain ⟨e'⟩ := Linear.equivalent hy (traced e hd hF ht)
  exact ⟨e ≪≫ e'⟩

end BCHM.Foundations.FlatFamily
end
