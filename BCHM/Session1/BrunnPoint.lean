module

public import BCHM.Session1.BrunnFlags
import BCHM.Session1.BoundedPivot
import BCHM.Session1.PrincipalDegree
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! A regular closed point supplies the rank estimate for a function field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session1.Brunn
open BCHM.Bounded.Pivot
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {n : ℕ}

private lemma at_point (hd : topologicalKrullDim X.S = n)
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (hr : IsRegularLocalRing (X.S.presheaf.stalk x)) :
    ProductBound k X.F n := by
  have := X.locallyFiniteType
  let R := X.S.presheaf.stalk x
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
  let : Algebra k R := (g ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have : IsScalarTower k R X.F := IsScalarTower.of_algebraMap_eq fun c =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) (g c)).symm
  have : Module.Finite k (ResidueField R) := residueFinite X x hc
  have hb : Function.Bijective ((Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap k R)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := ResidueField R)
  have he : topologicalKrullDim (closure ({x} : Set X.S)) = 0 := by
    rw [hc.closure_eq]
    exact topologicalKrullDim_eq_zero_of_subsingleton
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec x,he,zero_add] at hd
  obtain ⟨C⟩ := chart hd hb
  exact (local_product C).fractionRing

theorem product_bound (hd : topologicalKrullDim X.S = n) : ProductBound k X.F n := by
  have := X.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hreg := (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)
  obtain ⟨x,hr,hc⟩ := nonempty_inter_closedPoints (Z := AlgebraicGeometry.regularLocus X.S)
    ⟨genericPoint X.S,inferInstanceAs (IsRegularLocalRing X.F)⟩ hreg.isLocallyClosed
  exact at_point hd x hc hr

end BCHM.Session1.Brunn
end
