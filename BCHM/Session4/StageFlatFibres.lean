module

public import BCHM.Session4.StageFlatGraph
import BCHM.Session2.ResolutionLocus
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X U W Y B : Variety k}

/-- Above an open where the base modification is an isomorphism, each
fibre projects onto the corresponding fibre of the unmodified family. -/
theorem fibreImageOverIso (a : Modification W X) (f : X.S ⟶ B.S)
    (g : W.S ⟶ Y.S) (d : Modification Y B) (h : a.f ≫ f = g ≫ d.f)
    (V : B.S.Opens) (hd : IsIso (d.f ∣_ V)) (y : Y.S) (hy : d.f y ∈ V) :
    a.f '' (g ⁻¹' {y}) = f ⁻¹' {d.f y} := by
  have he (t : W.S) : f (a.f t) = d.f (g t) := congrArg (fun q : W.S ⟶ B.S => q t) h
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (he t).trans (congrArg d.f ht)
  · intro hx
    obtain ⟨w,rfl⟩ := Resolution.surjective a x
    have hu : d.f (g w) = d.f y := (he w).symm.trans hx
    have hgw : d.f (g w) ∈ V := by rwa [hu]
    have hwy := modificationInjectiveOnOpen d V hd hgw hy hu
    exact ⟨w,hwy,rfl⟩

/-- An open contained in the isomorphism locus of a proper modification
has an open image and is its whole inverse image. -/
theorem openImageOfSubopen (a : Modification W X) (U : X.S.Opens) (V : W.S.Opens)
    (hU : IsIso (a.f ∣_ U)) (hV : V ≤ a.f ⁻¹ᵁ U) :
    ∃ U' : X.S.Opens, U' ≤ U ∧ IsIso (a.f ∣_ U') ∧ a.f ⁻¹ᵁ U' = V := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  let U' : X.S.Opens := ⟨(a.f '' (V : Set W.S)ᶜ)ᶜ,
    (a.f.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have him (w : W.S) : a.f w ∈ U' ↔ w ∈ V := by
    constructor
    · intro hw
      by_contra hv
      exact hw ⟨w,hv,rfl⟩
    · intro hw
      rintro ⟨z,hz,he⟩
      have hwU : a.f w ∈ U := hV hw
      have hzU : a.f z ∈ U := by rwa [he]
      exact hz (modificationInjectiveOnOpen a U hU hzU (hV hw) he ▸ hw)
  have hle : U' ≤ U := by
    intro x hx
    obtain ⟨w,rfl⟩ := Resolution.surjective a x
    exact hV ((him w).mp hx)
  have hiso : IsIso (a.f ∣_ U') :=
    Resolution.iso_of_local a.f U' (fun x hx => ⟨U,hle hx,hU⟩)
  exact ⟨U',hle,hiso,by ext w; exact him w⟩

end BCHM.BPF
end
