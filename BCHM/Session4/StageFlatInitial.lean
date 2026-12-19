module

public import BCHM.Applications
public import BCHM.Session4.StageFlatFibres
public import BCHM.Session4.StageFlatDimension
public import BCHM.Session4.StageFlatAssemble
import BCHM.Session4.ExDimension

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X B : Variety k}

variable {L : Divisor X}

def MainGraphFlattening (G : NR.Graph X) (V : G.Y.S.Opens) : Prop :=
  ∃ (B T W : Variety k) (b : Modification B G.Y) (a : Modification T G.Γ)
    (g : T.S ⟶ B.S) (c : Modification W T) (n : ℕ),
    IsNormal B.S ∧ IsIso (b.f ∣_ V) ∧ IsIso (a.f ∣_ (G.q ⁻¹ᵁ V)) ∧
    (∃ h : a.f ≫ G.q = g ≫ b.f, IsClosedImmersion (Limits.pullback.lift a.f g h)) ∧
    ProjectiveOver g ∧ Flat g ∧ IsNormal W.S ∧ AlgebraicGeometry.IsFinite c.f ∧
    topologicalKrullDim G.Γ.S = topologicalKrullDim G.Y.S + n ∧
    Applications.Equidimensional (c.f ≫ g) n

/-- Flatten the original reduction graph on its specified proper open.
The finite normalization is an isomorphism above that open because the
original source is normal. -/
theorem mainTransformReduction (G : NR.Graph X) (hx : IsNormal X.S)
    (O : X.S.Opens) (V : G.Y.S.Opens) (hO : G.ProperOpen O V) (hV : G.Good L V)
    (hmain : ∀ V : G.Y.S.Opens, genericPoint G.Y.S ∈ V → Flat (G.q ∣_ V) → MainGraphFlattening G V) :
    ∃ (B W : Variety k) (b : Modification B G.Y) (a : Modification W G.Γ)
      (q : W.S ⟶ B.S) (n : ℕ), IsNormal B.S ∧ IsNormal W.S ∧
      IsIso (b.f ∣_ V) ∧ IsIso ((a.f ≫ G.p.f) ∣_ O) ∧
      a.f ≫ G.q = q ≫ b.f ∧ ProjectiveOver q ∧ Function.Surjective q ∧
      topologicalKrullDim W.S = topologicalKrullDim B.S + n ∧
      (∀ y : B.S, topologicalKrullDim (q.fiber y) ≤ n) := by
  obtain ⟨y,hy⟩ := hV.1
  have hη : genericPoint G.Y.S ∈ V := (genericPoint_specializes y).mem_open V.isOpen hy
  obtain ⟨B,T,W,b,a,g,c,n,hB,hb,ha,⟨he,_⟩,hg,_,hW,hc,hd,hdim⟩ :=
    hmain V hη hV.2.1
  let : AlgebraicGeometry.IsFinite c.f := hc
  let q := c.f ≫ g
  let p := NV.chainMod c a
  let pT := NV.chainMod a G.p
  have hcomm : p.f ≫ G.q = q ≫ b.f := by
    change (c.f ≫ a.f) ≫ G.q = (c.f ≫ g) ≫ b.f
    rw [Category.assoc,he,Category.assoc]
  have hproj : ProjectiveOver q := ⟨IsProjectiveMorphism.comp c.projective.1 hg.1,
    by unfold q; rw [Category.assoc,hg.2,c.projective.2]⟩
  have hpi : IsIso (pT.f ∣_ O) := by
    have ha' : IsIso (a.f ∣_ G.p.f ⁻¹ᵁ O) := hO.2.2.symm ▸ ha
    change IsIso ((a.f ≫ G.p.f) ∣_ O)
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' ha' hO.2.1
  have hηO : genericPoint X.S ∈ O := by
    obtain ⟨x,hx'⟩ := G.surj y
    have hpre : x ∈ G.p.f ⁻¹ᵁ O := by
      rw [hO.2.2]
      change G.q x ∈ V
      rwa [hx']
    exact (genericPoint_specializes (G.p.f x)).mem_open O.isOpen hpre
  have : Nonempty (pT.f ⁻¹ᵁ O).toScheme := by
    obtain ⟨x,he⟩ := Resolution.surjective pT (genericPoint X.S)
    refine ⟨⟨x,?_⟩⟩
    change pT.f x ∈ O
    rwa [he]
  have : IsNormal (pT.f ⁻¹ᵁ O).toScheme := flatNormalOver pT hx O hpi
  have : Nonempty (c.f ⁻¹ᵁ (pT.f ⁻¹ᵁ O)).toScheme := by
    obtain ⟨x,hx'⟩ := Classical.choice (show Nonempty (pT.f ⁻¹ᵁ O).toScheme from inferInstance)
    obtain ⟨w,rfl⟩ := Resolution.surjective c x
    exact ⟨⟨w,hx'⟩⟩
  have : IsIntegral (pT.f ⁻¹ᵁ O).toScheme := isIntegral_of_isOpenImmersion (pT.f ⁻¹ᵁ O).ι
  have : IsIntegral (c.f ⁻¹ᵁ (pT.f ⁻¹ᵁ O)).toScheme :=
    isIntegral_of_isOpenImmersion (c.f ⁻¹ᵁ (pT.f ⁻¹ᵁ O)).ι
  have hci : IsIso (c.f ∣_ (pT.f ⁻¹ᵁ O)) :=
    isIso_of_isIntegralHom_of_isBirational_of_isNormal _ (c.birational.morphismRestrict _)
  have hpio : IsIso ((p.f ≫ G.p.f) ∣_ O) := by
    change IsIso (((c.f ≫ a.f) ≫ G.p.f) ∣_ O)
    rw [Category.assoc,morphismRestrict_comp]
    exact IsIso.comp_isIso' hci hpi
  have hqsurj : Function.Surjective q := by
    have : IsProper q := isProper_of_isProjectiveMorphism _ hproj.1
    have hbη : b.f (genericPoint B.S) ∈ V := by
      rw [genericPointOfSurjection b.f (Resolution.surjective b)]
      exact hη
    have hge : p.f '' (q ⁻¹' {genericPoint B.S}) =
        G.q ⁻¹' {b.f (genericPoint B.S)} := fibreImageOverIso p G.q q b hcomm V hb (genericPoint B.S) hbη
    obtain ⟨x,hx'⟩ := G.surj (b.f (genericPoint B.S))
    obtain ⟨w,hw,_⟩ := hge.symm ▸ (show x ∈ G.q ⁻¹' {b.f (genericPoint B.S)} from hx')
    intro y
    exact (genericPoint_specializes y).mem_closed q.isClosedMap.isClosed_range ⟨w,hw⟩
  refine ⟨B,W,b,p,q,n,hB,hW,hb,hpio,hcomm,hproj,hqsurj,?_,
    fibreDimensionOfEquidimensional q hproj n hdim⟩
  rw [dimensionOfModification p,dimensionOfModification b]
  exact hd

end BCHM.BPF
end
