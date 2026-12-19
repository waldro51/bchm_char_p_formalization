module
public import BCHM.Session5.Residues
public import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Descent of a base twist through a surjective morphism. Normalize
the local equations by one frame at the generic image, and use the
transition units on the base to obtain the new equations. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
open Residues
variable {k : Type u} [Field k] {X Z U : Variety k}

theorem divisorOfEquations {I : Type*} (V : I → X.S.Opens) (f : I → X.F)
    (hv : ∀ x : X.S, ∃ i, x ∈ V i) (hf : ∀ i, f i ≠ 0)
    (hh : ∀ (P : Prime X), ∀ i j, P.val ∈ V i → P.val ∈ V j → ord P (f i / f j) = 0) :
    ∃ D : Divisor X, Cartier D ∧ ∀ i, EquationOn D (V i) (f i) := by
  choose i hi using hv
  let d := fun P : Prime X => (ord P (f (i P.val)) : ℝ)
  have he (P : Prime X) (j : I) (hp : P.val ∈ V j) : d P = ord P (f j) := by
    have e := hh P (i P.val) j (hi P.val) hp
    rw [ord, Scheme.ord_div _ (hf _) (hf _), sub_eq_zero] at e
    exact congrArg Int.cast e
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun j => (V j : Set X.S))
    (fun j => (V j).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨_,hi x⟩)
  have hfin : (Function.support d).Finite := by
    apply (s.finite_toSet.biUnion (fun j _ => finiteOrderSupport (f j))).subset
    intro P hp
    obtain ⟨j,hj,hm⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ P.val))
    exact Set.mem_iUnion₂.mpr ⟨j,hj,fun hz => hp ((he P j hm).trans (by simp [hz]))⟩
  refine ⟨Finsupp.ofSupportFinite d hfin, fun x => ?_, fun j => ⟨hf j, fun P hp => he P j hp⟩⟩
  exact ⟨V (i x), f (i x), hi x, hf _, fun P hp => he P _ hp⟩

theorem scalarAt (q : Z.S ⟶ U.S) (V : U.S.Opens) [Nonempty (q ⁻¹ᵁ V)]
    (y : Z.S) (hy : q y ∈ V) (s : Γ(U.S,V)) :
    scalar q V s = algebraMap (Z.S.presheaf.stalk y) Z.S.functionField
      (q.stalkMap y (U.S.presheaf.germ V _ hy s)) := by
  rw [Scheme.Hom.germ_stalkMap_apply,
    Z.S.algebraMap_germ_eq_germToFunctionField (U := q ⁻¹ᵁ V) hy]
  rfl

theorem descendTwist (g : X.S ⟶ Z.S) (q : Z.S ⟶ U.S) (hg : Function.Surjective g)
    {D : Divisor X} (h : BaseTwist (g ≫ q) D) :
    ∃ H : Divisor Z, BaseTwist q H ∧ RestrictsCartier g H D := by
  obtain ⟨hd,I,V,t,hV,ht,u,hu,hut⟩ := h
  let y := g (genericPoint X.S)
  have hv (z : Z.S) : ∃ i, z ∈ q ⁻¹ᵁ V i := by
    change ∃ i, q z ∈ V i
    exact Opens.mem_iSup.mp (show q z ∈ iSup V by rw [hV]; trivial)
  obtain ⟨b,hb⟩ := hv y
  change q y ∈ V b at hb
  let d (i : I) : Z.F :=
    if hi : q y ∈ V i then
      algebraMap (Z.S.presheaf.stalk y) Z.S.functionField
        (q.stalkMap y (U.S.presheaf.germ (V i ⊓ V b) _ ⟨hi,hb⟩ (u i b).val))
    else 1
  have hne (i : I) : d i ≠ 0 := by
    dsimp [d]
    split
    · exact (((u i b).isUnit.map (U.S.presheaf.germ _ _ _).hom).map
        (q.stalkMap y).hom |>.map (algebraMap _ Z.S.functionField)).ne_zero
    · exact one_ne_zero
  have hy (i : I) (z : Z.S) (hz : z ∈ q ⁻¹ᵁ V i) : q y ∈ V i := by
    obtain ⟨x,rfl⟩ := hg z
    exact ((genericPoint_spec X.S).specializes trivial).mem_open
      ((g ≫ q) ⁻¹ᵁ V i).isOpen hz
  have ratio (i j : I) (hi : q y ∈ V i) (hj : q y ∈ V j) [Nonempty (q ⁻¹ᵁ (V i ⊓ V j))] :
      scalar q (V i ⊓ V j) (u i j).val = d i / d j := by
    rw [eq_div_iff (hne _), scalarAt q (V i ⊓ V j) y ⟨hi,hj⟩]
    simp only [d, dite_eq_left hi, dite_eq_left hj, ← map_mul, hu i j _ ⟨hi,hj⟩ b hb]
  have he (i j : I) [Nonempty (q ⁻¹ᵁ (V i ⊓ V j))] :
      scalar q (V i ⊓ V j) (u i j).val = d i / d j := by
    obtain ⟨z,hz⟩ := Classical.arbitrary (q ⁻¹ᵁ (V i ⊓ V j))
    exact ratio _ _ (hy _ z hz.1) (hy _ z hz.2)
  have hzero (P : Prime Z) (i j : I) (hi : P.val ∈ q ⁻¹ᵁ V i) (hj : P.val ∈ q ⁻¹ᵁ V j) :
      ord P (d i / d j) = 0 := by
    have hP : P.val ∈ q ⁻¹ᵁ (V i ⊓ V j) := ⟨hi,hj⟩
    have : Nonempty (q ⁻¹ᵁ (V i ⊓ V j)) := ⟨⟨P.val,hP⟩⟩
    rw [← he i j]
    exact Scheme.ord_of_isUnit ((u i j).isUnit.map (q.app _).hom) hP
  obtain ⟨H,hH,hD⟩ := divisorOfEquations (fun i => q ⁻¹ᵁ V i) d hv hne hzero
  refine ⟨H, ⟨hH,I,V,d,hV,hD,u,hu,he⟩,hH,hd,d b,t b,⟨_,hb,hD b⟩,
    (ht b).1,fun P => ?_⟩
  obtain ⟨i,hi⟩ := hv (g P.val)
  have hη : q y ∈ V i ⊓ V b := ⟨hy _ _ hi,hb⟩
  have : Nonempty (q ⁻¹ᵁ (V i ⊓ V b)) := ⟨⟨y,hη⟩⟩
  have : Nonempty ((g ≫ q) ⁻¹ᵁ (V i ⊓ V b)) := ⟨⟨genericPoint X.S,hη⟩⟩
  refine ⟨d i,t i / t b,⟨_,hi,hD i⟩,?_,div_ne_zero (ht i).1 (ht b).1,?_⟩
  · rw [← he i b, ← hut i b]
    change RestrictsFunction g (scalar q _ _) (scalar (g ≫ q) _ _)
    rw [scalarAt q _ y hη]
    refine ⟨_,rfl,?_⟩
    rw [Scheme.Hom.germ_stalkMap_apply]
    unfold y
    erw [Scheme.Hom.germ_stalkMap_apply]
    rfl
  · rw [mul_div_cancel₀ _ (ht b).1]
    exact (ht i).2 P hi

end BCHM.Session5
end
end
