module

public import BCHM.Session2.FoundationsFormula
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegreeHom
import BCHM.Session1.BBVeryAmple
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.FrameRelations
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.PrincipalDegree
public import BCHM.Session5.DesFieldIntersection
import BCHM.Session5.DimCurve
import StacksFrontier.AlgebraicGeometry.EulerCharVanishing.Basic
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Analysis.SpecificLimits.Basic

/-! On a projective normal curve the degree of a rational Cartier sheaf is
the sum of the orders with residue degree weights. First compute both
degrees from the slope of the section count of a very ample system, then
subtract a common very ample twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open Stacks.Ample
open scoped Classical Topology
universe u
namespace BCHM.NR.LineDegree
open Session1 Foundations.Rational Bounded
variable {k : Type u} [Field k] {C : Variety k} (hn : IsNormal C.S)
    (hd : topologicalKrullDim C.S = 1) {D E : Divisor C}

def divisorClass (hc : Cartier D) : Stacks.Picard.ofScheme C.S :=
  Stacks.SheafOfModules.picardClass C.S.presheaf C.S.ringCatSheaf.property
    (sheaf hn D) (invertible hn D hc)

lemma addClass (hc : Cartier D) (he : Cartier E) :
    divisorClass hn (cartier_add hc he) = divisorClass hn hc + divisorClass hn he := by
  have hi := @Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ C.S.presheaf
    C.S.ringCatSheaf.property _ _ _ _ (invertible hn D hc) (invertible hn E he)
  refine Eq.trans ?_ (Stacks.SheafOfModules.picardClass_tensorSheaf _ _ _ _
    (invertible hn D hc) (invertible hn E he) hi).symm
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨(tensorIso hn D E hc he).symm⟩

lemma multipleClass (hc : Cartier D) {m : ℕ} (hm : 0 < m) :
    divisorClass hn (multiple_cartier D hc m) = m • divisorClass hn hc := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    generalize_proofs h
    revert h
    rw [succ_nsmul,succ_nsmul]
    intro h
    rw [addClass hn (multiple_cartier D hc m) hc,ih]

def unitEuler (C : Variety k) : ℤ :=
  ∑ᶠ p : ℕ, (-1 : ℤ)^p * (Module.finrank k
    (cohomologyOverField k C.toSpec (SheafOfModules.unit C.S.ringCatSheaf) p) : ℤ)

def degreeOf [IsProper C.toSpec] (hc : Cartier D) : ℤ :=
  invertibleCurveDegreeHom k C.toSpec hd.le (divisorClass hn hc)

lemma ampleSlope [IsProper C.toSpec] (hc : Cartier D) (he : CanEmbed (complete D 1) D) :
    ∀ᶠ m : ℕ in atTop, (hZero (m • D) : ℤ) = m * degreeOf hn hd hc + unitEuler C := by
  have hI : IsInvertibleModule C.S (sheaf hn D) := invertible hn D hc
  have hC := coherent hn 0 (zero_cartier C)
  obtain ⟨m₀,hm⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      C.toSpec (sheaf hn 0) (sheaf hn D) (ample_of_embed hn D he)
  filter_upwards [eventually_ge_atTop m₀,eventually_gt_atTop 0] with m hm' hm0
  have h (p : ℕ) (hp : 0 < p) : dimension hn (m • D) p = 0 := by
    let e := powerWithZeroIso hn D hc m hm0
    have h0 := isZero_cohomologyOverField_of_isZero_Hgroup k C.toSpec
      (Scheme.Modules.tensorObj (X := C.S) (sheaf hn 0)
        (tensorPowModule C.S (sheaf hn D) (m : ℤ))) p (hm m p hm' hp)
    have := ModuleCat.subsingleton_of_isZero h0
    exact (finrank_cohomologyOverField_eq_of_iso k C.toSpec e p).symm.trans
      Module.finrank_zero_of_subsingleton
  have hdeg : degreeOf hn hd (multiple_cartier D hc m) = m * degreeOf hn hd hc := by
    rw [degreeOf,multipleClass hn hc hm0,map_nsmul,nsmul_eq_mul]
    rfl
  have heq : degreeOf hn hd (multiple_cartier D hc m) =
      @invertibleCurveDegree k _ C.S C.toSpec _ hd.le (sheaf hn (m • D))
        (invertible hn _ (multiple_cartier D hc m)) :=
    invertibleCurveDegreeHom_picardClass k C.toSpec hd.le (sheaf hn (m • D))
      (invertible hn _ (multiple_cartier D hc m))
  rw [← hdeg,heq]
  change _ = ((∑ᶠ p : ℕ, (-1 : ℤ)^p * (dimension hn (m • D) p : ℤ)) - unitEuler C) + unitEuler C
  rw [sub_add_cancel,finsum_eq_sum_of_support_subset
    (f := fun p : ℕ => (-1 : ℤ)^p * (dimension hn (m • D) p : ℤ))
    (s := {0}) fun p hp => ?_]
  · simp [dimension_zero]
  · show p ∈ ({0} : Finset ℕ)
    by_contra hp'
    have h0 : 0 < p := Nat.pos_of_ne_zero (by simpa using hp')
    simp [h p h0] at hp

end BCHM.NR.LineDegree
end
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NR.LineDegree
open Session1 NV NV.Increment
variable {k : Type u} [Field k] {C : Variety k} {D : Divisor C}

lemma ofEulerSlope (hn : IsNormal C.S) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (hc : Cartier D) (ha : AbsAmple D)
    (δ b : ℤ) (hχ : ∀ᶠ m : ℕ in atTop, (hZero (m • D) : ℤ) = m * δ + b) :
    (δ : ℝ) = weighted C D := by
  obtain ⟨I⟩ := formOfDim (n := 1) hn hp (by simpa using hd)
  have h₁ : Tendsto (fun m : ℕ => (hZero (m • D) : ℝ) / (m : ℝ))
      atTop (𝓝 (weighted C D)) := by
    have h := I.normalized D hc ha
    have he : I.value (fun _ => D) = weighted C D := by
      rw [show (fun _ : Fin 1 => D) = Fin.cons D (fun _ : Fin 0 => D) by
        funext i;cases i using Fin.cases <;> simp]
      exact value_one_dim hn hp I (realCartier hc) _
    simpa only [Nat.factorial_one,Nat.cast_one,pow_one,one_mul,he] using h
  refine tendsto_nhds_unique ?_ h₁
  have h₂ := ((tendsto_const_nhds (x := (b:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_add (δ:ℝ)
  rw [add_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [hχ,eventually_gt_atTop 0] with m he hm
  have he' : (hZero (m • D) : ℝ) = m * (δ:ℝ) + b := by exact_mod_cast he
  rw [he',add_div,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

lemma unweighted [IsAlgClosed k] (hn : IsNormal C.S) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (D : Divisor C) :
    weighted C D = D.sum (fun _ t => t) := by
  let T := Dimension.CurveTheory.asCurve hp hd hn
  have he (P : Prime C) : fieldDegree C P = 1 := by
    have h := curve_residue_one T P
    rw [Scheme.Hom.residueDegree_eq_finrank] at h
    exact h
  simp [weighted_eq,he]

end BCHM.NR.LineDegree
end
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NR
open Session1 Foundations.Rational Bounded NV NV.Increment
variable {k : Type u} [Field k] {C : Variety k} {D : Divisor C}

namespace LineDegree

lemma weighted_degree (hn : IsNormal C.S) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) [IsProper C.toSpec] (hc : Cartier D) :
    (degreeOf hn hd hc : ℝ) = weighted C D := by
  obtain ⟨A,ha,_⟩ := effectiveAmple hn (overSpec C hp)
  obtain ⟨b,_,hb,n,s,hs,hg,hc'⟩ := BB.veryAmplePower hn hp (BB.affinePower (specIso k) ha)
  have he : Embedding (b • A) s := ⟨hb,hs,hg,hc'⟩
  obtain ⟨m,hm,hm'⟩ := ((GrowthBound.eventuallyEmbedded hn he (zero_cartier C)).and
    (GrowthBound.eventuallyEmbedded hn he hc)).exists
  simp only [add_zero] at hm
  have hs (E : Divisor C) (hc : Cartier E) (he : CanEmbed (complete E 1) E) :
      (degreeOf hn hd hc : ℝ) = weighted C E := by
    have ha : AbsAmple E := by
      obtain ⟨_,_,h,_⟩ := he
      exact GrowthBound.ample hp h
    exact ofEulerSlope hn hd hp hc ha _ _ (ampleSlope hn hd hc he)
  have h := hs _ (cartier_add (multiple_cartier _ hb m) hc) hm'
  rw [degreeOf,addClass hn (multiple_cartier _ hb m) hc,map_add,Int.cast_add,map_add] at h
  exact add_left_cancel ((congrArg (· + (degreeOf hn hd hc : ℝ))
    (hs _ (multiple_cartier _ hb m) hm)).symm.trans h)

end LineDegree

theorem picardDegree_zero_iff [IsAlgClosed k] (C : Variety k) (_hs : NV.Regular C)
    (hn : IsNormal C.S) (hd : topologicalKrullDim C.S = 1)
    (hp : IsHProjective C.toSpec) (E : Divisor C) (hc : Cartier E) :
    letI : IsProper C.toSpec := isProper_of_isProjectiveMorphism _ hp
    invertibleCurveDegreeHom k C.toSpec hd.le
      (Stacks.SheafOfModules.picardClass C.S.presheaf C.S.ringCatSheaf.property
        (sheaf hn E) (invertible hn E hc)) = 0 ↔ E.sum (fun _ t => t) = 0 := by
  letI : IsProper C.toSpec := isProper_of_isProjectiveMorphism _ hp
  change LineDegree.degreeOf hn hd hc = 0 ↔ _
  rw [← LineDegree.unweighted hn hd hp,← LineDegree.weighted_degree hn hd hp hc,Int.cast_eq_zero]

end BCHM.NR
end
