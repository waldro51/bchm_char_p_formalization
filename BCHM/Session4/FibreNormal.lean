module

public import BCHM.Session4.FibreBigPresentation
public import BCHM.Session4.FibreFullDimension
import BCHM.Session2.Sections
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.Topology.Dimension.SpecializingSurjection

/-! The normal case of the fibre criterion by the fixed and moving
parts of the system generated on the generic fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session4
variable {k : Type u} [Field k] {d : ℕ} {X Y : Variety k}
  {D : Divisor X} {L : Line X.S} {π : X.S ⟶ Y.S}

/-- Either the original line bundle is big, or its pullback is
trivial up to a power over the generic point of a smaller quotient. -/
theorem genericAlternatives [IsAlgClosed k] [IsAffine Y.S]
    (hx : IsNormal X.S) (hp : ProjectiveOver π) (hs : Function.Surjective π)
    (hd : topologicalKrullDim X.S ≤ (d+1 : ℕ))
    (hD : Cartier D) (hL : Presents L D) (hf : ∀ y, Fibrewise π L y) :
    Big π D ∨ ∃ (W Z : Variety k) (a : Modification W X)
      (f : W.S ⟶ Z.S) (q : Z.S ⟶ Y.S),
      Contraction f ∧ ProjectiveOver q ∧ f ≫ q = a.f ≫ π ∧
      topologicalKrullDim Z.S ≤ d ∧ TrivialPower L (f.fiberι (genericPoint Z.S) ≫ a.f) := by
  obtain ⟨m,hm,hg⟩ := Fibrewise.genericSystem hx hs hL hf
  obtain ⟨s,hs',hs''⟩ := hg (genericPoint X.S) (genericImage π hs)
  obtain ⟨R,hm'⟩ := NV.buildParts hx D m hm (Comparison.cartierNat hD m) ⟨s,hs''.1,hs'⟩
  have hp' : ProjectiveOver (R.a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp R.a.projective.1 hp.1,by rw [Category.assoc,hp.2,R.a.projective.2]⟩
  obtain ⟨Z,f,q,n,H,hc,hq,he,hn,ha,hr⟩ := semiFactor R.normal hp'
    ⟨R.m,R.pos,R.freeCartier⟩ (freePartGenerated R)
  by_cases hz : topologicalKrullDim Z.S ≤ d
  · right
    have hs₁ : Function.Surjective q := by
      intro y
      obtain ⟨w,hw⟩ := hs.comp (Resolution.surjective R.a) y
      exact ⟨f w,by rw [← Scheme.Hom.comp_apply,he]; exact hw⟩
    have hF := fixedPartVertical (π := π) hx hD R (by rw [hm']; exact hg)
    exact ⟨R.Y,Z,R.a,f,q,hc,hq,he,hz,freePartTrivial hx hD hL R hF f hc q hs₁ he hn hr⟩
  · left
    have := isProper_of_isProjectiveMorphism _ hc.1.1
    apply freePartBig hx hp hD R f hc q hq he hn ha hr
    have hle : topologicalKrullDim R.Y.S ≤ (d+1 : ℕ) := by
      rw [dimensionOfModification R.a]
      exact hd
    refine le_antisymm (hle.trans ?_)
      (Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
        f f.continuous hc.2.2.1 (Or.inl f.isClosedMap.specializingMap))
    obtain ⟨e,he'⟩ := dimensionNatural Z
    rw [he'] at hz ⊢
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun h => hz (Nat.cast_le.mpr h)))

/-- Normal induction only requires the connected-fibre criterion through
dimension `d`. It does not require resolution in dimension `d+1`. -/
theorem normalCaseOfConnected [IsAlgClosed k] {p : ℕ} [CharP k p] (hchar : p.Prime)
    (ih : ConnectedCase k d) : NormalCase k (d+1) := by
  apply FibreProblem.normalOfAffineIntegral
  intro P ha hx hi hy
  have := P.finite
  have := LocallyOfFiniteType.isLocallyNoetherian P.base
  have := isProper_of_isProjectiveMorphism _ P.projective
  have := LocallyOfFiniteType.isLocallyNoetherian P.π
  have hqp := Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform P.base
    (Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom P.base P.finite)
  let Y : Variety k := ⟨P.Y,P.base,hqp⟩
  let X : Variety k := ⟨P.X,P.π ≫ P.base,
    Resolution.quasiProjective_comp (X := Y) P.π P.projective⟩
  have hp : ProjectiveOver (X := X) (U := Y) P.π := ⟨P.projective,rfl⟩
  obtain ⟨D,hD,hL⟩ := Line.exists_presentation (X := X) P.L
  rcases genericAlternatives hx hp P.surjective P.dim hD hL P.fibres with hb | h
  · exact generatedOfBig hchar ih hx hp P.dim hD hL P.fibres hb
  · obtain ⟨W,Z,a,f,q,hc,hq,he,hd,hg⟩ := h
    exact P.fromGenericContraction ih hx a.f a.projective.1
      (Resolution.surjective a) f hc.1 hc.2.2.1 q he hd hg

end BCHM.BPF
end
