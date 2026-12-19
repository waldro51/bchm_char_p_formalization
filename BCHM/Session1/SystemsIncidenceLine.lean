module

public import BCHM.Session1.SystemsIncidenceBase
import BCHM.Session5.ProductGeometry
import BCHM.Session3.OpenModel
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.KrullDimension.Polynomial


/-! The affine line over a variety. The incidence theorem only asks
for projectivity over the new base, so a single affine chart suffices. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}

abbrev Index := ULift.{u} (Fin 1)

set_option maxHeartbeats 900000 in
def line (X : Variety k) : Variety k := by
  let p := 𝔸(Index; X.S) ↘ X.S
  have hp : Smooth p := inferInstanceAs (Smooth (𝔸(Index; X.S) ↘ X.S))
  have := LocallyOfFiniteType.isLocallyNoetherian p
  refine ⟨_,p ≫ X.toSpec,?_⟩
  obtain ⟨_,M,hi,ha⟩ := isQuasiProjective_of_isHQuasiProjective X.toSpec X.quasiProjective
  have hM := isAmple_of_isRelativelyAmple_of_isAffine X.toSpec M ha
  have h := isHQuasiProjective_of_isAmple_base_of_isAffineHom
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform p M hM
  have h₁ := (isQuasiProjective_iff_hProjectiveIsQuasiProjective p).mpr
    (isQuasiProjective_of_isHQuasiProjective p h)
  have h₂ := (isQuasiProjective_iff_hProjectiveIsQuasiProjective X.toSpec).mpr
    (isQuasiProjective_of_isHQuasiProjective X.toSpec X.quasiProjective)
  exact isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform _
    ((isQuasiProjective_iff_hProjectiveIsQuasiProjective _).mp
      (IsQuasiProjective.comp _ _ h₁ h₂))

abbrev proj (X : Variety k) : (line X).S ⟶ X.S := 𝔸(Index; X.S) ↘ X.S

abbrev lineMap (f : X.S ⟶ U.S) : (line X).S ⟶ (line U).S := AffineSpace.map Index f

theorem linePullback (π : X.S ⟶ U.S) : IsPullback (proj X) (lineMap π) π (proj U) :=
  (AffineSpace.isPullback_map (n := Index) π).flip

instance lineSmooth (X : Variety k) : Smooth (proj X) :=
  inferInstanceAs (Smooth (𝔸(Index; X.S) ↘ X.S))

instance lineSurjective (X : Variety k) : Surjective (proj X) :=
  inferInstanceAs (Surjective (𝔸(Index; X.S) ↘ X.S))

theorem lineRegular (hs : Smooth X.toSpec) : Smooth (line X).toSpec :=
  inferInstanceAs (Smooth (proj X ≫ X.toSpec))

private theorem openDim (i : X.S ⟶ Y.S) [IsOpenImmersion i] :
    topologicalKrullDim X.S = topologicalKrullDim Y.S := by
  have := Y.locallyFiniteType
  exact i.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    (topologicalKrullDim_eq_of_isOpen k Y.S Y.toSpec _ i.isOpenEmbedding.isOpen_range
      (Set.range_nonempty i)).symm

theorem affineLineDim (X : Variety k) [IsAffine X.S] :
    topologicalKrullDim (line X).S = topologicalKrullDim X.S + 1 := by
  let R := Γ(X.S,⊤)
  have e : topologicalKrullDim X.S = ringKrullDim R :=
    ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso X.S.isoSpec)).isHomeomorph.topologicalKrullDim_eq).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top X.S⟩
  rw [e]
  calc
    _ = topologicalKrullDim (PrimeSpectrum (MvPolynomial Index R)) :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
        (AffineSpace.isoOfIsAffine Index X.S))).isHomeomorph.topologicalKrullDim_eq
    _ = ringKrullDim (MvPolynomial Index R) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    _ = _ := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ENat.card_eq_coe_natCard]
      simp [Index]

theorem lineDim (X : Variety k) :
    topologicalKrullDim (line X).S = topologicalKrullDim X.S + 1 := by
  obtain ⟨A,ha,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (genericPoint X.S))
  let Y := Session3.Open.openPart X A ⟨_,hx⟩
  let i : Y.S ⟶ X.S := A.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion A.ι)
  have : IsAffine Y.S := ha
  have : IsOpenImmersion (lineMap i) := MorphismProperty.of_isPullback (linePullback i) inferInstance
  rw [← openDim i,← openDim (lineMap i),affineLineDim]


variable [IsAlgClosed k]

theorem lineNormal (h : IsNormal X.S) : IsNormal (line X).S := by
  let Z := Spec (.of k)
  let q := 𝔸(Index; Z) ↘ Z
  have : IsNormal 𝔸(Index; Z) :=
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field q)
  have := NR.Product.normal_pullback X.toSpec q
  exact isNormal_of_iso ((AffineSpace.isPullback_map (n := Index) X.toSpec).flip.isoPullback)

theorem lineContraction (h : Contraction π) (hx : IsNormal X.S) :
    Contraction (lineMap π) :=
  flatContraction (linePullback π) h (lineNormal hx) (lineNormal h.2.1) rfl rfl

end BCHM.Bounded.Incidence
end
