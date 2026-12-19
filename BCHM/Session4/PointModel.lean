module

public import BCHM.Session4.RegularBlowup
public import BCHM.Session4.PointBlowup
public import BCHM.Session4.StageRestrict
public import BCHM.Session4.StageIdeal
public import BCHM.Session4.Perturb
public import BCHM.Session4.ExDimension
public import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open BPF
variable {k : Type u} [Field k] {X Y W Z U : Variety k}
  {π : X.S ⟶ U.S} {L : Divisor X}

theorem surjectiveLift (g : Modification Z Y) {f : W.S ⟶ Z.S} (hf : ProjectiveOver f)
    (hs : Function.Surjective (f ≫ g.f)) : Function.Surjective f := by
  have := isProper_of_isProjectiveMorphism _ g.projective.1
  have := isProper_of_isProjectiveMorphism _ hf.1
  have : Finite (irreducibleComponents Z.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents Y.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V,hd,hiso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational g.f g.birational
    (Or.inl inferInstance) (Or.inl ⟨inferInstance,inferInstance⟩)
  have hη : g.f (genericPoint Z.S) ∈ V := by
    obtain ⟨y,hy⟩ := hd.nonempty
    obtain ⟨x,rfl⟩ := Resolution.surjective g y
    exact ((genericPoint_specializes x).map g.f.continuous).mem_open V.isOpen hy
  obtain ⟨x,hx⟩ := hs (g.f (genericPoint Z.S))
  have he : f x = genericPoint Z.S := by
    let u : (g.f ⁻¹ᵁ V).toScheme := ⟨f x,show g.f (f x) ∈ V from hx.symm ▸ hη⟩
    let v : (g.f ⁻¹ᵁ V).toScheme := ⟨genericPoint Z.S,hη⟩
    have h : (g.f ∣_ V) u = (g.f ∣_ V) v := by
      apply Subtype.ext
      rw [morphismRestrict_base_coe,morphismRestrict_base_coe]
      exact hx
    exact congrArg Subtype.val ((g.f ∣_ V).homeomorph.injective h)
  intro z
  exact (genericPoint_specializes z).mem_closed f.isClosedMap.isClosed_range ⟨x,he⟩

/-- Normalize the blowup of the pulled back point ideal. Its morphism to
the point blowup is surjective, so every curve there has a multisection. -/
theorem pointModel (R : BPF.Quotient π L) (T : Replacement R)
    (g : Modification Z R.Y) (hg : BlowupOf (PointIdeal R) g.f) :
    ∃ (V : Variety k) (r : Modification V T.W) (f : V.S ⟶ Z.S),
      IsNormal V.S ∧ ProjectiveOver f ∧ Function.Surjective f ∧
      f ≫ g.f = r.f ≫ T.a.f ≫ R.b := by
  let p := T.a.f ≫ R.b
  have hp : ProjectiveOver p := ⟨IsProjectiveMorphism.comp T.a.projective.1 R.contraction.1.1,
    by rw [Category.assoc,R.contraction.1.2,T.a.projective.2]⟩
  have hs : Function.Surjective p := R.contraction.2.2.1.comp (Resolution.surjective T.a)
  let I := (PointIdeal R).comap p
  have hη : genericPoint T.W.S ∉ I.support := by
    change genericPoint T.W.S ∉ (I.support : Set T.W.S)
    rw [show (I.support : Set T.W.S) = T.b.f ⁻¹' support T.S by
      rw [T.fibre]
      unfold I p
      rw [Scheme.IdealSheafData.support_comap]
      change (T.a.f ≫ R.b) ⁻¹' ((PointIdeal R).support : Set R.Y.S) = _
      rw [PointIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl]
    intro h
    obtain ⟨v,hv⟩ := Resolution.surjective T.b (genericPoint T.T.S)
    apply genericOutside T.S
    rw [← hv]
    exact ((genericPoint_specializes v).map T.b.f.continuous).mem_closed (supportClosed T.S) h
  obtain ⟨A,a,ha,_⟩ := Applications.blowupModification I hη
  have hinv : ∀ y, InvertibleAt ((PointIdeal R).comap (a.f ≫ p)) y := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact ha.1
  obtain ⟨b,hb,_⟩ := hg.2 _ _ hinv
  obtain ⟨V,d,hd,_,_⟩ := Applications.finiteNormalization A
  let r := composeModification d a
  have he : (d.f ≫ b) ≫ g.f = r.f ≫ p := by rw [Category.assoc,hb,← Category.assoc]; rfl
  have hf : ProjectiveOver (d.f ≫ b) := by
    have := isProper_of_isProjectiveMorphism _ g.projective.1
    exact ⟨IsProjectiveMorphism.of_comp _ g.f
      (by rw [he]; exact IsProjectiveMorphism.comp r.projective.1 hp.1),
      by rw [← g.projective.2,← Category.assoc,he,Category.assoc,hp.2,r.projective.2]⟩
  exact ⟨V,r,_,hd,hf,surjectiveLift g hf (by rw [he]; exact hs.comp (Resolution.surjective r)),he⟩

end BCHM.Session4
end
end
