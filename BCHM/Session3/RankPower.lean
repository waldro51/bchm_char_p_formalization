module

public import BCHM.Session3.RankAmple
import BCHM.Session2.FoundationsFormula
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The affine nonvanishing test on rational sections is equivalent to
relative ampleness of the associated line bundle. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.NonvanishingLocusRestrict Stacks.SectionPowerOpen
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational
variable {k : Type u} [Field k] {X W : Variety k} {π : X.S ⟶ W.S}
  (hx : IsNormal X.S) (D : Divisor X) [IsInvertibleModule X.S (sheaf hx D)]

private theorem test_section (hd : Cartier D) (U : X.S.Opens)
    (m : ℕ) (hm : 0 < m) (z : X.F) (hz : IsSection D U m z) :
    ∃ s : Γ(tensorPowModule X.S (sheaf hx D) (m : ℤ),U),
      ∀ y : X.S, y ∈ nonvanishingLocusOn (tensorPowModule X.S (sheaf hx D) (m : ℤ)) U s ↔ y ∈ U ∧ GeneratesAt D m z y := by
  have hz' : IsSection (m • D) U 1 z := by simpa [IsSection,nsmul_eq_mul] using hz
  let e := (powerIso hx D hd m hm).symm
  let N : X.S.Modules := sheaf hx (m • D)
  let t : Γ(N,U) := localSection hx _ hz'
  refine ⟨Scheme.Modules.Hom.app (X := X.S) e.hom U t,fun y => ?_⟩
  rw [locus_congr e U t]
  simpa [GeneratesAt,nsmul_eq_mul] using
    local_nonvanishing hx _ (multiple_cartier D hd m) hz' y

private theorem test_power (hd : Cartier D) (U : X.S.Opens) (hU : Nonempty U)
    (m : ℕ) (hm : 0 < m) (s : Γ(tensorPowModule X.S (sheaf hx D) (m : ℤ),U)) :
    ∃ z : X.F, IsSection D U m z ∧
      ∀ y : X.S, y ∈ nonvanishingLocusOn (tensorPowModule X.S (sheaf hx D) (m : ℤ)) U s ↔ y ∈ U ∧ GeneratesAt D m z y := by
  let e := powerIso hx D hd m hm
  let t : space hx (m • D) U := Scheme.Modules.Hom.app (X := X.S) e.hom U s
  let z := t.val ⟨hU⟩
  have hz : IsSection (m • D) U 1 z := t.property _
  refine ⟨z,by simpa [IsSection,nsmul_eq_mul] using hz,fun y => ?_⟩
  have he : Scheme.Modules.Hom.app (X := X.S) e.hom U s = localSection hx _ hz := by
    refine Subtype.ext (funext fun h => ?_)
    exact congrArg t.val (Subsingleton.elim _ _)
  rw [← locus_congr e U s,he]
  simpa [GeneratesAt,nsmul_eq_mul] using
    local_nonvanishing hx _ (multiple_cartier D hd m) hz y

theorem relatively_ample (hπ : ProjectiveOver π) (hd : Cartier D) :
    Stacks.RelativeAmple.IsRelativelyAmple π (sheaf hx D) ↔ AmpleCartier π D := by
  have := isProper_of_isProjectiveMorphism π hπ.1
  constructor
  · intro h
    refine ⟨hd,fun V x hxV => ?_⟩
    let U := π ⁻¹ᵁ V.1
    have hU : x ∈ U := hxV
    have he := h.2 V.1 V.2
    haveI : CompactSpace U := he.1
    obtain ⟨m,hm,s,hx',hA⟩ := (power_test _ U).mp he x hU
    obtain ⟨z,hz,heq⟩ := test_power hx D hd U ⟨⟨x,hU⟩⟩ m hm s
    exact ⟨m,z,_,hm,hz,hx',hA,heq⟩
  · intro h
    refine ⟨inferInstance,fun V hV => ?_⟩
    let U := π ⁻¹ᵁ V
    haveI : CompactSpace U := isCompact_iff_compactSpace.mp (π.isCompact_preimage hV.isCompact)
    apply (power_test _ U).mpr
    intro x hxV
    obtain ⟨m,z,A,hm,hz,hxA,hA,he⟩ := h.2 ⟨V,hV⟩ x hxV
    obtain ⟨s,hs⟩ := test_section hx D hd U m hm z hz
    have : IsInvertibleModule X.S (tensorPowModule X.S (sheaf hx D) (m : ℤ)) :=
      isInvertibleModule_tensorPowModule X.S (sheaf hx D) (m : ℤ)
    have heq : nonvanishingOpenOn (tensorPowModule X.S (sheaf hx D) (m : ℤ)) U s = A :=
      SetLike.ext fun y => (hs y).trans (he y).symm
    exact ⟨m,hm,s,heq.symm ▸ hxA,heq.symm ▸ hA⟩

end BCHM.Session3.Rank
end
