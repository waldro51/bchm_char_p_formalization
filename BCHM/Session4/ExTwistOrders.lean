module

public import BCHM.Session2.FoundationsSheaf
public import BCHM.Session4.ExLocalNum
public import BCHM.Session4.StageIdeal
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
public import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackGenerator
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic

/-! The relative numerical class of a section of a base-twisted divisor. -/
universe u

set_option maxHeartbeats 1200000

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.Divisors
open BCHM.Foundations.Rational
open scoped Classical

namespace BCHM.Session4

variable {k : Type u} [Field k] {X : Variety k}

private theorem ordOfCommonPrincipalStalk (P : Prime X) (f g : X.S.presheaf.stalk P.val)
    (hg : g ≠ 0) (h : Ideal.span {f} = Ideal.span {g}) :
    ord P (algebraMap _ X.S.functionField f) = ord P (algebraMap _ X.S.functionField g) := by
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  unfold ord
  rw [← hu,map_mul,Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hg)
    (Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero),
    Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,add_zero]

/-- On a base chart identify the cut's section with a rational
section of a Cartier divisor. The zero scheme then has the canonical
coefficient formula there. -/
theorem cutOrdersOfLocalFrame (hx : IsNormal X.S) (D H : Divisor X)
    (L : X.S.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L] (s : Γ(L,⊤))
    (hH : BPF.IdealDivisor (AlgebraicGeometry.zeroScheme X.S L s) H)
    (V : X.S.Opens) (z : X.F) (hz : z ≠ 0)
    (hChart : ∀ P : Prime X, P.val ∈ V →
      ∃ (A : X.S.affineOpens) (r : X.F) (g : Γ(L,A.val)) (t : Γ(X.S,A.val)),
        ∃ (hA : P.val ∈ A.val), r ≠ 0 ∧
        D P = (ord P r : ℝ) ∧
        Function.Bijective (fun c : Γ(X.S,A.val) => c • g) ∧
        L.presheaf.map (homOfLE le_top).op s = t • g ∧
        (letI : Nonempty A.val := ⟨⟨P.val,hA⟩⟩
         X.S.germToFunctionField A.val t = z*r)) :
    EquationOn (H-D) V z := by
  refine ⟨hz,fun P hP => ?_⟩
  obtain ⟨A,r,g,t,hA,hr,hD,hg,ht,he⟩ := hChart P hP
  letI : Nonempty A.val := ⟨⟨P.val,hA⟩⟩
  obtain ⟨B,hB,t',hBdef,ht',hHP⟩ := hH P.val
  let e := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X.S,A.val) Γ(L,A.val) g) hg
  have hAdef := AlgebraicGeometry.zeroScheme_ideal_of_trivialization X.S L s A e.symm t
    (by rw [ht]; exact e.symm_apply_apply t)
  have hAStalk := IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span
    (U := A) hA hAdef
  have hBStalk := IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span
    (U := B) hB hBdef
  have ht'ne : X.S.presheaf.germ B.val P.val hB t' ≠ 0 :=
    fun h => ht' (by rw [h,map_zero])
  have hOrd := ordOfCommonPrincipalStalk P _ _ ht'ne (hAStalk.symm.trans hBStalk)
  rw [X.S.algebraMap_germ_eq_germToFunctionField hA,he,ord,Scheme.ord_mul hz hr] at hOrd
  rw [Finsupp.sub_apply,hHP P hB,hD,← hOrd,Int.cast_add]
  simp only [ord]
  ring

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.Divisors
open BCHM.Foundations.Rational
open scoped Classical

namespace BCHM.Session4
variable {k : Type u} [Field k] {X : Variety k}

/-- Compatibility of a local module trivialization identifies the
coefficients of a twisted section with a single rational function
times the local equations of the Cartier divisor. -/
theorem equationOnOfRationalTwistFrame (hx : IsNormal X.S) (D H : Divisor X)
    (hD : Cartier D) (L : X.S.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L]
    (s : Γ(L,⊤)) (hs : s ≠ 0)
    (hH : BPF.IdealDivisor (AlgebraicGeometry.zeroScheme X.S L s) H)
    (V : X.S.Opens) [Nonempty V]
    (e : ∀ (U : X.S.Opens), U ≤ V → Γ(L,U) ≃ₗ[Γ(X.S,U)] space hx D U)
    (he : ∀ (U : X.S.Opens) (hU : U ≤ V) (t : Γ(L,V)),
      e U hU (L.presheaf.map (homOfLE hU).op t) =
        (sheaf hx D).val.map (homOfLE hU).op (e V le_rfl t)) :
    ∃ z : X.F, EquationOn (H-D) V z := by
  let zV := e V le_rfl (L.presheaf.map (homOfLE le_top).op s)
  let z := zV.val ⟨inferInstance⟩
  have hz : z ≠ 0 := by
    intro h0
    have heq : zV = 0 := Subtype.ext (funext fun _ => h0)
    have hsV : L.presheaf.map (homOfLE le_top).op s = 0 := (e V le_rfl).injective (by
      dsimp only [zV] at heq
      rwa [map_zero])
    exact hs (eq_zero_of_map_le_top_eq_zero_of_isIntegral L s (U := V) hsV)
  refine ⟨z,cutOrdersOfLocalFrame hx D H L s hH V z hz ?_⟩
  intro P hP
  obtain ⟨T,r,hPalt,hr,hT⟩ := hD P.val
  obtain ⟨U,hU,hPU,hUVT⟩ := exists_isAffineOpen_mem_and_subset
    (show P.val ∈ V ⊓ T from ⟨hP,hPalt⟩)
  let A : X.S.affineOpens := ⟨U,hU⟩
  have huV : U ≤ V := hUVT.trans inf_le_left
  have huT : U ≤ T := hUVT.trans inf_le_right
  let d : space hx D U := frame hx D hr (fun Q hQ => hT Q (huT hQ))
  let g := (e U huV).symm d
  have hgen : Function.Bijective (fun c : Γ(X.S,U) => c • g) := by
    have hd := trivial hx D hr (fun Q hQ => hT Q (huT hQ)) U le_rfl
    simp only [homOfLE_refl,op_id,Functor.map_id,ConcreteCategory.id_apply] at hd
    have hcomp : (fun c : Γ(X.S,U) => c • g) =
        (e U huV).symm ∘ (fun c : Γ(X.S,U) => c • d) := by
      funext c
      exact (map_smul (e U huV).symm c d).symm
    rw [hcomp]
    exact (e U huV).symm.bijective.comp hd
  obtain ⟨t,ht⟩ := hgen.surjective (L.presheaf.map (homOfLE le_top).op s)
  refine ⟨A,r,g,t,hPU,hr,hT P hPalt,hgen,ht.symm,?_⟩
  letI : Nonempty U := ⟨⟨P.val,hPU⟩⟩
  have hsU : e U huV (L.presheaf.map (homOfLE le_top).op s) =
      (sheaf hx D).val.map (homOfLE huV).op zV := by
    rw [← homOfLE_comp huV (show V ≤ ⊤ from le_top),op_comp,Functor.map_comp,
      ConcreteCategory.comp_apply]
    exact he U huV _
  rw [← ht,map_smul,show e U huV g = d from (e U huV).apply_symm_apply d] at hsU
  have htFF : X.S.germToFunctionField U t * r⁻¹ = z :=
    congrArg (fun d : space hx D U => d.val ⟨inferInstance⟩) hsU
  change X.S.germToFunctionField U t = z * r
  rw [← htFF,inv_mul_cancel_right₀ hr]

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.Divisors Stacks.RelativeVeryAmple
open BCHM.Foundations.Rational
open scoped Classical

namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}

/-- The zero divisor in a base-twisted Cartier module has the relative
numerical class of the Cartier divisor. -/
theorem numericalOfTwistedCartierSection (q : X.S ⟶ U.S) (hx : IsNormal X.S)
    (D H : Divisor X) (hD : Cartier D) (hH : Cartier H)
    (M : U.S.Modules) [IsInvertibleModule U.S M]
    (L : X.S.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L]
    (ε : L ≅ tensorModules X.S (sheaf hx D) ((Scheme.Modules.pullback q).obj M))
    (s : Γ(L,⊤)) (hs : s ≠ 0)
    (hEq : BPF.IdealDivisor (AlgebraicGeometry.zeroScheme X.S L s) H) : NumEq q H D := by
  apply numericalOfBaseLocalEquations hx D H hD hH
  intro u
  obtain ⟨V,hu,m,hm⟩ := Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible
    (X := U.S.toRingedSpace) M u
  let W := q ⁻¹ᵁ V
  by_cases hW : Nonempty W
  · letI := hW
    let G : Stacks.SheafOfModules.GeneratorSections U.S.toRingedSpace M V := ⟨m,hm⟩
    let B := (Scheme.Modules.pullback q).obj M
    let G' : Stacks.SheafOfModules.GeneratorSections X.S.toRingedSpace B W :=
      Stacks.SheafOfModules.pullbackGenerator q M inferInstance V G
    let θ := Stacks.SheafOfModules.isoUnitOver B W G'.val G'.property
    let ρ := Stacks.SheafOfModules.TensorOver.tensorOverIsoOfTrivial
      (X := X.S.toRingedSpace) W (sheaf hx D) B θ
    let I₀ (A : X.S.Opens) (hA : A ≤ W) : (Over W)ᵒᵖ := op (Over.mk (homOfLE hA))
    let E (A : X.S.Opens) (hA : A ≤ W) : Γ(L,A) ≃ₗ[Γ(X.S,A)] space hx D A :=
      let e₁ : Γ(L,A) ≃ₗ[Γ(X.S,A)] Γ(tensorModules X.S (sheaf hx D) B,A) :=
        ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op A)).mapIso ε).toLinearEquiv
      let e₂ : Γ(tensorModules X.S (sheaf hx D) B,A) ≃ₗ[Γ(X.S,A)] space hx D A :=
        ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (I₀ A hA)).mapIso ρ).toLinearEquiv
      e₁.trans e₂
    have hE (A : X.S.Opens) (hA : A ≤ W) (t : Γ(L,W)) :
        E A hA (L.presheaf.map (homOfLE hA).op t) =
          (sheaf hx D).val.map (homOfLE hA).op (E W le_rfl t) := by
      let j : I₀ W le_rfl ⟶ I₀ A hA :=
        (Over.homMk (homOfLE hA) (Subsingleton.elim _ _)).op
      have h₁ := PresheafOfModules.naturality_apply ε.hom.val (homOfLE hA).op t
      have h₂ := PresheafOfModules.naturality_apply ρ.hom.val j (ε.hom.val.app (op W) t)
      change ρ.hom.val.app (I₀ A hA)
        (ε.hom.val.app (op A) (L.val.map (homOfLE hA).op t)) = _
      rw [h₁]
      exact h₂
    obtain ⟨z,hz⟩ := equationOnOfRationalTwistFrame hx D H hD L s hs hEq W E hE
    exact ⟨V,z,hu,hz⟩
  · exact ⟨V,1,hu,one_ne_zero,fun P hP => (hW ⟨⟨P.val,hP⟩⟩).elim⟩

end BCHM.Session4
end
