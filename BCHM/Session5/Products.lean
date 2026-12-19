module

public import BCHM.Session5.ProductSections
public import BCHM.Session5.ProductGeometry
import BCHM.Session5.FieldGeometry
import BCHM.Session5.Avoid
import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! The product variety is normal without a smoothness assumption. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace BCHM.NR.Product
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

set_option maxHeartbeats 900000 in
theorem exists_product (hx : IsNormal X.S) (hy : IsNormal Y.S) : Nonempty (Product X Y) := by
  have := varietyFiniteType X
  have := varietyFiniteType Y
  let q := pullback.snd X.toSpec Y.toSpec
  have := geometric X.toSpec
  have : IsLocallyNoetherian (pullback X.toSpec Y.toSpec) :=
    LocallyOfFiniteType.isLocallyNoetherian q
  have hq := (isQuasiProjective_iff_hProjectiveIsQuasiProjective q).mpr
    (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective _
      (NV.ScalarExtension.quasiProjectivePull X.toSpec X.quasiProjective Y.toSpec))
  have hyq := (isQuasiProjective_iff_hProjectiveIsQuasiProjective Y.toSpec).mpr
    (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective _ Y.quasiProjective)
  have hp := Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform _
    ((isQuasiProjective_iff_hProjectiveIsQuasiProjective _).mp
      (IsQuasiProjective.comp _ _ hq hyq))
  let W : Variety k := ⟨_,q ≫ Y.toSpec,hp⟩
  exact ⟨⟨W,pullback.fst _ _,q,pullback.condition,.of_hasPullback _ _,
    normal_pullback X.toSpec Y.toSpec⟩⟩

end BCHM.NR.Product
end
