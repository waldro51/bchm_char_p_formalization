module

public import BCHM.Session4.FibreDimensions
public import BCHM.Session1.SystemsIncidenceBase
public import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.AffineBase
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Descent.FpqcDescentProperties.NoetherianNormalDecomposition
import StacksFrontier.AlgebraicGeometry.Scheme.ClopenIdempotent
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Topology.Connected.Clopen

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.Separate
variable {k : Type u} [Field k] {X U V : Variety k} {π : X.S ⟶ U.S}

theorem integralNeighbourhood (hu : IsNormal U.S) {T : Scheme.{u}} (f : T ⟶ U.S) [Etale f]
    (x : T) (A : U.S.Opens) (hx : f x ∈ A) :
    ∃ (V : Variety k) (i : V.S ⟶ T), IsOpenImmersion i ∧ IsAffine V.S ∧
      i ≫ f ≫ U.toSpec = V.toSpec ∧ x ∈ Set.range i ∧ ⊤ ≤ (i ≫ f) ⁻¹ᵁ A := by
  have := finiteTypeStructure U
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨ι, W, _, hW, ⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct_integral_normal T).mp
    (isNormal_of_etale f)
  obtain ⟨⟨j,z⟩,hz⟩ := (sigmaMk W).surjective (e.hom.base x)
  let g := Sigma.ι W j ≫ e.inv
  have hg : g z = x := by
    change e.inv.base ((Sigma.ι W j).base z) = x
    rw [← sigmaMk_mk,hz]
    change (e.hom ≫ e.inv).base x = x
    rw [e.hom_inv_id]
    rfl
  have hz' : z ∈ (g ≫ f) ⁻¹ᵁ A := by change f (g z) ∈ A; rwa [hg]
  obtain ⟨O,ho,hO,hle⟩ := exists_isAffineOpen_mem_and_subset hz'
  let i := O.ι ≫ g
  have := hW j
  have : IsAffine O.toScheme := ho
  have : Nonempty O.toScheme := ⟨⟨z,hO⟩⟩
  have : AlgebraicGeometry.IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f ≫ U.toSpec)
  have hq : Stacks.HProjective.IsHQuasiProjective (i ≫ f ≫ U.toSpec) := by
    apply isHQuasiProjective_of_isQuasiProjective_of_isAffineBase
    apply (isQuasiProjective_iff_hProjectiveIsQuasiProjective _).mpr
    exact Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom _ inferInstance
  let Z : Variety k := ⟨O.toScheme,i ≫ f ≫ U.toSpec,hq⟩
  exact ⟨Z,i,inferInstance,inferInstance,rfl,⟨⟨z,hO⟩,hg⟩,fun y _ => hle y.property⟩

theorem connectedBySections (T : Scheme.{u}) [Nonempty T] [IsDomain Γ(T,⊤)] :
    ConnectedSpace T := by
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance,fun C hC => ?_⟩
  obtain ⟨e,he,h⟩ := Scheme.exists_isIdempotentElem_basicOpen_eq C hC
  rw [← h]
  rcases he.eq_zero_or_one with h0|h1
  · left; rw [h0,Scheme.basicOpen_zero]; rfl
  · right; rw [h1,Scheme.basicOpen_of_isUnit _ isUnit_one]; rfl

/-- One affine chart suffices to see that the total space after base
change has a domain as its ring of global sections. -/
theorem globalSections (hc : Contraction π) (f : V.S ⟶ U.S) [Flat f] [IsAffine V.S]
    (A : U.S.Opens) (ha : IsAffineOpen A) (hle : ⊤ ≤ f ⁻¹ᵁ A) :
    IsIso ((pullback.snd π f).app ⊤) := by
  have := isProper_of_isProjectiveMorphism π hc.1.1
  have hs := IsPullback.of_hasPullback π f
  have hq := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right hs hle le_rfl
    (UY := (pullback.snd π f) ⁻¹ᵁ ⊤) (by
      simp_rw [← Scheme.Hom.comp_preimage,hs.w,Scheme.Hom.comp_preimage,
        ← Scheme.Hom.preimage_inf,inf_eq_right.mpr hle])
    ha (isAffineOpen_top _) (π.isCompact_preimage ha.isCompact) (π.isQuasiSeparated_preimage ha.isQuasiSeparated)
  have eq := (isIso_pushoutSection_iff ..).mp hq
  rw [Scheme.Hom.app_eq_appLE]
  exact eq.isIso_inr_of_isIso (by rw [← Scheme.Hom.app_eq_appLE]; exact hc.2.2.2 _)

theorem liftContraction (hx : IsNormal X.S) (hc : Contraction π) (f : V.S ⟶ U.S)
    [Etale f] [IsAffine V.S] (hf : f ≫ U.toSpec = V.toSpec)
    (A : U.S.Opens) (ha : IsAffineOpen A) (hle : ⊤ ≤ f ⁻¹ᵁ A) :
    ∃ (Y : Variety k) (g : Y.S ⟶ X.S) (v : Y.S ⟶ V.S),
      IsNormal Y.S ∧ IsPullback g v π f ∧ Contraction v := by
  let v := pullback.snd π f
  let g := pullback.fst π f
  have hv := IsProjectiveMorphism.baseChange hc.1.1 f
  have := isProper_of_isProjectiveMorphism v hv
  have : Surjective π := ⟨hc.2.2.1⟩
  have : Surjective v := inferInstanceAs (Surjective (pullback.snd π f))
  have : Nonempty ↥(pullback π f) :=
    ⟨(this.surj (genericPoint V.S)).choose⟩
  have : IsNormal U.S := hc.2.1
  have hn := isNormal_of_etale f
  have hY := isNormal_of_etale g
  have := V.compact
  have := LocallyOfFiniteType.isLocallyNoetherian v
  have : CompactSpace ↥(pullback π f) := QuasiCompact.compactSpace_of_compactSpace v
  have : AlgebraicGeometry.IsNoetherian (pullback π f) := {}
  have hΓ := globalSections hc f A ha hle
  have hi : IsIso v.appTop := by
    exact hΓ
  let e := (asIso v.appTop).commRingCatIsoToRingEquiv
  have : IsDomain Γ(pullback π f,⊤) := Function.Injective.isDomain e.symm e.symm.injective
  have := connectedBySections (pullback π f)
  have := irreducibleSpace_of_isNormal_of_connectedSpace (pullback π f) hY
  have := isIntegral_of_irreducibleSpace_of_isReduced (pullback π f)
  let Y : Variety k := ⟨pullback π f,v ≫ V.toSpec,Resolution.quasiProjective_comp (X:=V) v hv⟩
  have he : g ≫ X.toSpec = Y.toSpec := by
    change g ≫ X.toSpec = v ≫ V.toSpec
    rw [← hf,← Category.assoc,← show g ≫ π = v ≫ f from pullback.condition,Category.assoc,hc.1.2]
  have hs : IsPullback g v π f := IsPullback.of_hasPullback _ _
  exact ⟨Y,g,v,hY,hs,Bounded.Incidence.flatContraction (Y:=Y) hs hc hY hn he hf⟩

end BCHM.Session4.Separate
end
