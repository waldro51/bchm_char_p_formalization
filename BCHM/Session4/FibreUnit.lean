module

public import BCHM.Types.BasePointFree
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X : Scheme.{u}} {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- On a connected proper scheme over a field a global regular function
invertible somewhere is invertible everywhere. This includes nonreduced
scheme fibres over nonclosed residue fields. -/
theorem unitOnFibre (f : X ⟶ Spec (.of K)) [IsProper f] [PreconnectedSpace X]
    (s : Γ(X,⊤)) {x : X} (h : IsUnit (X.presheaf.germ ⊤ x trivial s)) (y : X) :
    IsUnit (X.presheaf.germ ⊤ y trivial s) := by
  let Y := Spec (.of K)
  let R := Γ(Y,⊤)
  let B := Γ(X,⊤)
  let := ((Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField K)).toField
  let : Algebra R B := f.appTop.hom.toAlgebra
  let A := Algebra.adjoin R ({s} : Set B)
  have hs : IsIntegral R s := isIntegral_appTop_of_universallyClosed f s
  have : Module.Finite R A := Algebra.finite_adjoin_simple_of_isIntegral hs
  have : IsArtinianRing A := IsArtinianRing.of_finite R _
  have : DiscreteTopology (Spec (.of A)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum A))
  let i := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom A.val.toRingHom)
  have he : i x = i y := (isPreconnected_univ.image i i.continuous.continuousOn).subsingleton
    ⟨x,trivial,rfl⟩ ⟨y,trivial,rfl⟩
  rw [← X.mem_basicOpen _ _ (Opens.mem_top _),← X.toSpecΓ_preimage_basicOpen] at h ⊢
  let a : A := ⟨s,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  change i x ∈ PrimeSpectrum.basicOpen a at h
  change i y ∈ PrimeSpectrum.basicOpen a
  rwa [← he]

end BCHM.BPF
end
