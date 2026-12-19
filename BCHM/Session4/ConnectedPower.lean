module

public import BCHM.Session4.ConnectedFinite
public import StacksFrontier.AlgebraicGeometry.Frobenius
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y : Scheme.{u}}

private theorem awayPowerZero {A : Type u} [CommRing A] {x : A} (hx : x = 0) :
    Subsingleton (Localization.Away x) :=
  IsLocalization.subsingleton (M := Submonoid.powers x) ⟨1, by simp [hx]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Adjoining one section gives a finite intermediate algebra. Its
spectrum is a universal homeomorphism over the affine target, so a
Frobenius power of that section descends. -/
theorem ConnectedOver.sectionPower {p : ℕ} (hp : p.Prime)
    (hchar : (p : Γ(Y,⊤)) = 0)
    (f : X ⟶ Y) [IsProper f] [IsAffine Y] (hs : Function.Surjective f)
    (hc : ConnectedOver f Set.univ) (s : Γ(X,⊤)) :
    ∃ e : ℕ, ∃ t : Γ(Y,⊤), f.appTop t = s^(p^e) := by
  let R := Γ(Y,⊤)
  let B := Γ(X,⊤)
  letI : Algebra R B := f.appTop.hom.toAlgebra
  let A := Algebra.adjoin R ({s} : Set B)
  let i : R →+* A := algebraMap R A
  let j : A →+* B := A.val.toRingHom
  have hj : Function.Injective j := Subtype.val_injective
  have hint (b : B) : IsIntegral R b := isIntegral_appTop_of_universallyClosed f b
  have hi : i.Finite := Algebra.finite_adjoin_simple_of_isIntegral (hint s)
  have hint' : j.IsIntegral := fun b => (hint b).tower_top
  let u := Spec.map (CommRingCat.ofHom j)
  let v := Spec.map (CommRingCat.ofHom i)
  let g := X.toSpecΓ ≫ u
  have hcomp : g ≫ v = f ≫ Y.toSpecΓ := by
    rw [Scheme.toSpecΓ_naturality,Category.assoc]
    unfold u v
    rw [← Spec.map_comp]
    rfl
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  have : UniversallyClosed X.toSpecΓ :=
    UniversallyClosed.of_comp_of_isSeparated _ (Spec.map f.appTop)
  have hsur : Function.Surjective g := (show Function.Surjective u from
    hint'.comap_surjective hj).comp X.toSpecΓ.surjective
  have hs' : Function.Surjective v := by
    intro z
    obtain ⟨y,rfl⟩ := Y.toSpecΓ.surjective z
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨g x,congrArg (fun r : X ⟶ _ => r x) hcomp⟩
  have hc' : ConnectedOver (g ≫ v) Set.univ := by
    rw [hcomp]
    have hpb : IsPullback (𝟙 X) (f ≫ Y.toSpecΓ) f (inv Y.toSpecΓ) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    exact hc.baseChange hpb
  have : AlgebraicGeometry.IsFinite v := (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr hi
  have hh := (hc'.forward hsur).finiteHomeomorphism hs'
  have := awayPowerZero hchar
  have := awayPowerZero (congrArg i hchar |>.trans (map_zero i))
  obtain ⟨_,hpow⟩ :=
    (universalHomeomorphism_iff_locallyNilpotent_ker_and_pow_mem_range i p hp
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩).mp hh
  obtain ⟨e,_,t,ht⟩ := hpow ⟨s,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  exact ⟨e,t,(congrArg j ht).trans (map_pow j _ _)⟩

end BCHM.BPF
end
end
