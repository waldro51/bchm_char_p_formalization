module

public import BCHM.Session2.FoundationsFormula
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegreeHom
import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
import StacksFrontier.AlgebraicGeometry.EulerCharVanishing.Basic
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyAtTheTerminalObject
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CohomologyPresheafComparison
import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.SpectralSpaces

/-!
# The degree of a rational invertible sheaf on a proper normal curve

The constant field may be larger than the ground field. The trivial
divisor contributes its full Euler characteristic in the degree formula.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.HProjective Stacks.Cohomology Stacks.Cohomology.AffineBase
open scoped Classical
universe u

namespace BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S) [hProper : IsProper X.toSpec]
attribute [local instance] Variety.scalars

include hx hProper in
theorem hZero_zero_pos : 0 < hZero (0 : Divisor X) := by
  let M := sheaf hx 0
  have : M.IsCoherent := coherent hx 0 (zero_cartier X)
  have := finiteDimensional_cohomologyOverField_of_isProper k X.toSpec M 0
  let r : k →+* Γ(X.S,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom
  let F := ModuleCat.restrictScalars.{u} r
  let e := (eqToIso (cohomologyOverField_eq_restrictScalars_appTop k X.toSpec M 0)) ≪≫
    F.mapIso ((moduleGlobalSections X.S).rightDerivedZeroIsoSelf.app M)
  have ha : IsSection (0 : Divisor X) ⊤ 1 1 := Or.inr fun _ _ => by simp [ord]
  let a := (⟨fun _ => 1,fun _ => ha⟩ : space hx 0 ⊤)
  have hn : a ≠ 0 := fun h => one_ne_zero
    (congrFun (congrArg Subtype.val h) ⟨inferInstance⟩)
  rw [← dimension_zero hx]
  refine (Module.finrank_pos_iff (R := k)
    (M := cohomologyOverField k X.toSpec M 0)).mpr ⟨⟨e.inv a,e.inv 0,?_⟩⟩
  exact fun h => hn (e.toLinearEquiv.symm.injective h)

private theorem vanishing_curve (D : Divisor X) (hd : topologicalKrullDim X.S = 1)
    (p : ℕ) (hp : 1 < p) : dimension hx D p = 0 := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have hdim : topologicalKrullDim X.S ≤ ((1 : ℕ) : WithBot ℕ∞) := by simpa using hd.le
  let J := Opens.grothendieckTopology X.S
  have : HasExt.{u} (Sheaf J AddCommGrpCat.{u}) := hasExt_of_enoughInjectives _
  let F := (SheafOfModules.toSheaf.{u} X.S.ringCatSheaf).obj (sheaf hx D)
  have h := (ModuleComparison.isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf
    J X.S.ringCatSheaf ⊤ p (sheaf hx D)).mpr
    (AddCommGrpCat.isZero_iff_subsingleton.mpr
      ((TerminalCohomology.subsingleton_H_iff_subsingleton_H'_top F p).mp
        (Stacks.CohomologyVanishing.subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le
          hdim hp F)))
  have := ModuleCat.subsingleton_of_isZero
    (isZero_cohomologyOverField_of_isZero_Hgroup k X.toSpec (sheaf hx D) p h)
  exact Module.finrank_zero_of_subsingleton

private theorem chi_curve (D : Divisor X) (hd : topologicalKrullDim X.S = 1) :
    (∑ᶠ n, (-1 : ℤ)^n * (Module.finrank k
      (cohomologyOverField k X.toSpec (sheaf hx D) n) : ℤ)) =
    (hZero D : ℤ) - dimension hx D 1 := by
  change (∑ᶠ p : ℕ, (-1 : ℤ)^p * (dimension hx D p : ℤ)) = _
  rw [finsum_eq_sum_of_support_subset
    (f := fun p : ℕ => (-1 : ℤ)^p * (dimension hx D p : ℤ))
    (s := Finset.range 2) fun p hp => ?_]
  · rw [Finset.sum_range_succ,Finset.sum_range_one,dimension_zero]
    ring
  · by_contra hn
    simp only [Finset.coe_range,Set.mem_Iio,not_lt] at hn
    simp [vanishing_curve hx D hd p hn] at hp

private theorem degree_zero (hd : topologicalKrullDim X.S = 1) :
    @invertibleCurveDegree k _ X.S X.toSpec _ hd.le (sheaf hx 0)
      (invertible hx 0 (zero_cartier X)) = 0 := by
  let L := sheaf hx 0
  have hi := invertible hx 0 (zero_cartier X)
  have ht := @Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ X.S.presheaf
    X.S.ringCatSheaf.property _ _ _ _ hi hi
  let e := tensorIso hx 0 0 (zero_cartier X) (zero_cartier X) ≪≫
    eqToIso (congrArg (fun D => (show X.S.Modules from sheaf hx D)) (zero_add 0))
  have h := (@invertibleCurveDegree_eq_of_iso k _ X.S X.toSpec _ hd.le _ L ht hi e).symm.trans
    (@invertibleCurveDegree_tensorSheaf_eq_add k _ X.S X.toSpec _ hd.le L L hi hi ht)
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem curve_degree_formula (D : Divisor X) (hd : topologicalKrullDim X.S = 1)
    (hc : Cartier D) :
    @invertibleCurveDegree k _ X.S X.toSpec _ hd.le (sheaf hx D) (invertible hx D hc) =
      ((hZero D : ℤ) - dimension hx D 1) -
      ((hZero (0 : Divisor X) : ℤ) - dimension hx 0 1) := by
  have h := degree_zero hx hd
  unfold invertibleCurveDegree at h ⊢
  rw [chi_curve hx 0 hd,sub_eq_zero] at h
  rw [chi_curve hx D hd,← h]

end BCHM.Foundations.Rational
end
