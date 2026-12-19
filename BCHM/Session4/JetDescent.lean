module

public import BCHM.Session4.JetModule
public import BCHM.Session4.JetPull
public import BCHM.Session4.JetRepresentation
import BCHM.Session4.FibreDimensions
import BCHM.Session1.KleimanWeight
import StacksFrontier.AlgebraicGeometry.AmpleFiniteSurjective.Basic
import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Ample RingedSpaceModuleAdjunction
open scoped Classical
universe u
namespace BCHM.BPF.Jets
open Session1.Kleiman Foundations.Rational
variable {k : Type u} [Field k] {X Z W U : Variety k}
  {I : X.S.IdealSheafData} {D : Divisor X} {q : Modification Z X} {c : ℕ}
  {H E : Divisor W} {r : Modification W X} {π : X.S ⟶ U.S}

theorem presentation (hx : IsNormal X.S) (b : Modification W Z)
    (hr : b.f ≫ q.f = r.f) (hh : PullsTo r D H) (he : IdealDivisor (I.comap r.f) E)
    (P : Line Z.S) (f : P.I → Z.F) (hne : ∀ i, Nonempty (P.V i))
    (hf : ∀ i, ∀ y ∈ P.V i, JetFrame q I D c y (f i))
    (ht : ∀ i j, ∀ [Nonempty ((P.V i ⊓ P.V j) : Z.S.Opens)],
      Z.S.germToFunctionField _ (P.u i j).val = f i / f j) :
    Presents (P.pull b.f) (H-c • E) := by
  refine ⟨fun i => b.pull (f i),fun i => ?_,fun i j hv => ?_⟩
  · have := hne i
    exact equationPull hx b hr hh he (hf i)
  · have hu : Nonempty (b.f ⁻¹ᵁ (P.V i ⊓ P.V j)) := hv
    obtain ⟨x,hx'⟩ := Classical.choice hu
    have : Nonempty (P.V i ⊓ P.V j : Z.S.Opens) := ⟨⟨b.f x,hx'⟩⟩
    change W.S.germToFunctionField (b.f ⁻¹ᵁ (P.V i ⊓ P.V j))
      (b.f.app _ (P.u i j).val) = b.pull (f i) / b.pull (f j)
    rw [← W.S.algebraMap_germ_eq_germToFunctionField hx',
      ← Scheme.Hom.germ_stalkMap_apply b.f _ x hx',b.pull_stalk,
      Z.S.algebraMap_germ_eq_germToFunctionField (U := P.V i ⊓ P.V j) (x := b.f x) hx',
      ht i j,map_div₀]

theorem descend (P : Line Z.S) (b : Modification W Z)
    (hp : IsHProjective Z.toSpec) (hw : IsNormal W.S) (hb : IsFinite b.f)
    {ρ : W.S ⟶ U.S} (hρ : ProjectiveOver ρ) (hu : IsAffine U.S)
    (hP : Presents (P.pull b.f) H) (ha : AmpleCartier ρ H) :
    letI := invModule P 1
    Stacks.Ample.IsAmple Z.S (P.tensorModule 1) := by
  letI := invModule P 1
  have : IsProper Z.toSpec := isProper_of_isProjectiveMorphism _ hp
  have : Surjective b.f := ⟨Resolution.surjective b⟩
  have : IsInvertibleModule W.S (sheaf hw H) := invertible hw H ha.1
  have harr : Stacks.Ample.IsAmple W.S (sheaf hw H) :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple ρ (sheaf hw H)).mp
      ((relatively_ample hw H hρ ha.1).mpr ha)
  obtain ⟨e⟩ := presentationIso hw hP
  have : IsInvertibleModule W.S ((modulePullback b.f.toLRSHom.toShHom).obj (P.tensorModule 1)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback b.f _
  exact Stacks.AmpleFiniteSurjective.isAmple_of_isAmple_modulePullback b.f (P.tensorModule 1)
    k Z.toSpec (transport (e ≪≫ (pullIso P b.f).symm) harr)

/-- The section criterion on the original, possibly nonnormal blowup. -/
theorem ample (hx : IsNormal X.S) (hu : IsAffine U.S) (h₀ : PointBase U)
    (hπ : ProjectiveOver π) (hq : BlowupOf I q.f)
    (b : Modification W Z) (hw : IsNormal W.S) (hb : IsFinite b.f)
    (he : IdealDivisor (I.comap r.f) E) (hr : b.f ≫ q.f = r.f)
    {m : ℕ} (hm : 0 < m) (hd : Cartier (m • D)) (hh : PullsTo r (m • D) H)
    (ha : AmpleCartier (r.f ≫ π) (H-(m*c) • E)) : JetAmple q I D c := by
  have hp : ProjectiveOver (q.f ≫ π) := ⟨IsProjectiveMorphism.comp q.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,q.projective.2]⟩
  have hρ : ProjectiveOver (r.f ≫ π) := ⟨IsProjectiveMorphism.comp r.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,r.projective.2]⟩
  obtain ⟨P,f,hne,hf,ht⟩ := charts hx hq hd (m*c)
  have hP := presentation hx b hr hh he P f hne hf ht
  have hL := descend P b (Session4.projectiveOfPoint hp hu h₀) hw hb hρ hu hP ha
  refine ⟨m,hm,hd,fun y => ?_⟩
  obtain ⟨n,s,O,hn,hy,hO,hs⟩ :=
    witness P f (fun i x h => frame_ne_zero (hf i x h)) ht hL y
  refine ⟨n,s,O,hn,hy,hO,fun x => ?_⟩
  obtain ⟨i,a,hi,hb',he'⟩ := hs x
  exact ⟨f i,a,hf i x hi,hb',he'⟩

end BCHM.BPF.Jets
end
