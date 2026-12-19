module
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import BCHM.Session3.RankSpread
public import BCHM.Session3.RankCurveTest
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Pullback along a constant closed fibre commutes with restriction to
a fixed curve. Relative ampleness there gives an open condition. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.RelativeAmple Stacks.RelativeVeryAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open Stacks.RelativeAmpleBaseChange (pullbackModuleCompIso pullbackModuleCongr)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational
variable {k : Type u} [Field k] [IsAlgClosed k] {X V T : Scheme.{u}}
    {p : V ⟶ X} {t : V ⟶ T} {s : X ⟶ Spec (.of k)} {d : T ⟶ Spec (.of k)}
    [LocallyOfFiniteType d] (sq : IsPullback p t s d)

def sectionAt (y : closedPoints T) : X ⟶ V :=
  sq.lift (𝟙 X) (s ≫ pointOfClosedPoint d y.val (show IsClosed {y.val} from y.property)) (by simp)

@[reassoc (attr := simp)]
lemma sectionAt_fst (y : closedPoints T) : sectionAt sq y ≫ p = 𝟙 X := by
  simp [sectionAt]

@[reassoc (attr := simp)]
lemma sectionAt_snd (y : closedPoints T) : sectionAt sq y ≫ t =
    s ≫ pointOfClosedPoint d y.val (show IsClosed {y.val} from y.property) := by
  simp [sectionAt]

theorem sectionAt_pullback (y : closedPoints T) :
    IsPullback (sectionAt sq y) s t (pointOfClosedPoint d y.val (show IsClosed {y.val} from y.property)) := by
  apply IsPullback.of_right _ (sectionAt_snd sq y) sq
  rw [sectionAt_fst,pointOfClosedPoint_comp]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem fibre_test (hopen : FibreOpen.{u}) [IsProper s] [AlgebraicGeometry.IsNoetherian T]
    (L : V.Modules) [IsInvertibleModule V L] (y : closedPoints T) :
    y.val ∈ ampleLocus t L ↔ IsRelativelyAmple s (pullbackModule (sectionAt sq y) L) := by
  have : IsProper t := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have hp := sectionAt_pullback sq y
  constructor
  · intro h
    exact relative_of_image hp inferInstance L (fun z => by simpa using h)
  intro h
  apply hopen t L y.val
  apply fibre_of_factor hp _ (T.fromSpecResidueField y.val ≫ d) _ L h
  rw [← SpecMap_residueFieldIsoBase_inv d y.val (show IsClosed {y.val} from y.property)]
  simp only [pointOfClosedPoint,← Category.assoc,← Spec.map_comp,Iso.hom_inv_id,
    Spec.map_id,Category.id_comp]

variable {A : Variety k} {b : V ⟶ A.S} (h : IsPullback b t A.toSpec d)
    [AlgebraicGeometry.IsNoetherian T]

include h in
theorem curve_sign_locus (hopen : FibreOpen.{u}) (hx : IsNormal A.S)
    (L : V.Modules) [IsInvertibleModule V L] (C : Curve A) :
    ∃ U : Set T, IsOpen U ∧ ∀ y : closedPoints T, ∀ D : Divisor A, Cartier D →
      (pullbackModule (sectionAt h y) L ≅ sheaf hx D) →
      (y.val ∈ U ↔ 0 < degree C D) := by
  let R := pullback C.T.toSpec d
  let r : R ⟶ C.T.S := pullback.fst _ _
  let q : R ⟶ T := pullback.snd _ _
  have sr : IsPullback r q C.T.toSpec d := IsPullback.of_hasPullback _ _
  let j : R ⟶ V := h.lift (r ≫ C.f) q (by rw [Category.assoc,C.overK,sr.w])
  have jb : j ≫ b = r ≫ C.f := by simp [j]
  have jt : j ≫ t = q := by simp [j]
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  refine ⟨_,open_ampleLocus q (pullbackModule j L),fun y D hD e => ?_⟩
  have he : sectionAt sr y ≫ j = C.f ≫ sectionAt h y := by
    apply h.hom_ext
    · simp [jb]
    · rw [Category.assoc,jt,sectionAt_snd,Category.assoc,sectionAt_snd,
        ← Category.assoc,C.overK]
  let i := (pullbackModuleCompIso (sectionAt sr y) j L).symm ≪≫
    pullbackModuleCongr he L ≪≫ pullbackModuleCompIso C.f (sectionAt h y) L
  rw [fibre_test sr hopen,isRelativelyAmple_congr _ _ _ i,curve_test hx C hD e]

end BCHM.Session3.Rank
end
