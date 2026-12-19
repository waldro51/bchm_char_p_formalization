module

public import BCHM.Session5.MovLateData
public import BCHM.Session5.MovUniformPull
import BCHM.Session5.Ample
import BCHM.Session5.DesModels
import BCHM.Session5.DropClasses
import BCHM.Session5.MovBases
import BCHM.Session5.MovNef
import Mathlib.Tactic.Linarith

/-! Recover a framed pullback from the ample base after the tilt. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] {X Y W Z U : Variety k}

lemma principalRestricts (f : X.S ⟶ Z.S) {D : Divisor X} (he : D ∈ principalSpace X) :
    Restricts f 0 D := by
  obtain ⟨n,c,A,hA,hE⟩ := (show RLinEq D 0 from he)
  rw [sub_zero] at hE
  refine ⟨n,c,fun _ => 0,A,fun i => ?_,by simp,hE⟩
  obtain ⟨s,hs⟩ := hA i
  have h0 : LocalEquation (0 : Divisor Z) (f (genericPoint X.S)) 1 :=
    ⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩
  refine ⟨(restrict_zero f).1,principalCartier hs,1,s,h0,hs.1,fun P => ?_⟩
  exact ⟨1,1,⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩,
    ⟨1,by rw [map_one,div_one],map_one _⟩,one_ne_zero,by rw [mul_one,hs.2]⟩

lemma transferPullback (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    {f : X.S ⟶ Z.S} {g : Y.S ⟶ Z.S} (hf : Contraction f) (hg : Contraction g)
    (a : Modification W X) (b : Modification W Y) (e : a.f ≫ f = b.f ≫ g)
    {D : Divisor X} {E : Divisor Y} {F : Divisor W} {M : Divisor Z}
    (hD : RCartier D) (hE : RCartier E) (h : Restricts f M D)
    (ha : PullsTo a D F) (hb : PullsTo b E F) : Restricts g M E := by
  have hM : RCartier M := by
    obtain ⟨n,c,A,B,h,a,_⟩ := h
    exact ⟨n,c,A,fun i => (h i).1,a⟩
  obtain ⟨B,hB,hb'⟩ := properExists hg.2.2.1 hg.2.1 hM
  obtain ⟨C,hC,_⟩ := pullbackExists hy hw b B hB
  have hc := properComposition hg.2.2.1 (Resolution.surjective b) hg.2.1 hy hb'
    (pullProper _ hy hw hB hC)
  rw [← e] at hc
  obtain ⟨A,hA,ha'⟩ := pushPrincipal b (framedPullback a hw hf hx h hD ha hc)
  have hp := pullProper b hy hw (realSub hE hB) (Session4.pullsSub _ hb hC)
  have eq : A = E-B := by
    ext P
    obtain ⟨Q,hQ,_⟩ := b.primeOver hy P
    exact ((properPull _ ha').pushesTo hy hw P Q hQ).symm.trans
      ((properPull _ hp).pushesTo hy hw P Q hQ)
  rw [eq] at hA
  simpa only [smul_zero,add_zero,one_smul,add_sub_cancel] using
    NV.restrictLinear (properToRestricts hg.2.2.1 hg.2.1 hb') (principalRestricts g hA) 1

lemma primeQC (hq : QFactorial X) (E : Prime X) : QCartier E.divisor := by
  refine hq _ (fun F => ?_)
  by_cases h : F = E
  · exact ⟨1,by simp [Prime.divisor,h]⟩
  exact ⟨0,by simp [Prime.divisor,Finsupp.single_apply,Ne.symm h]⟩

lemma primeSupport (E : Prime X) : support E.divisor = E.locus := by
  simp [support,Prime.divisor]

lemma degreeOff [IsAlgClosed k] (hx : IsNormal X.S) (hq : QFactorial X)
    {D : Divisor X} (C : Curve X) (h : ∀ y, C.f y ∉ support D) :
    degree C D = 0 := by
  have hd : D = ∑ E ∈ D.support, D E • E.divisor := by
    ext F
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Prime.divisor,
      Finsupp.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · rfl
    exact Finsupp.notMem_support_iff.mp (by assumption)
  conv_lhs => arg 2;rw [hd]
  suffices ∀ I : Finset (Prime X), I ⊆ D.support →
      degree C (∑ E ∈ I, D E • E.divisor) = 0 by exact this _ le_rfl
  intro I hi
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hz := linearDegree hx C 0 0 1 realZero realZero
    simpa using hz.symm
  | @insert E I he ih =>
    have h₀ := degreeZeroAway hx (primeQC hq E) C (fun x hx => h x
      (Set.mem_iUnion₂.mpr ⟨E,hi (Finset.mem_insert_self _ _),by rwa [primeSupport] at hx⟩))
    rw [Finset.sum_insert he,add_comm,linearDegree hx C _ _ _ (realCartierOfFactorial hq _)
      (realCartierOfFactorial hq _),ih (Finset.subset_insert _ _ |>.trans hi),h₀,mul_zero,add_zero]

variable [IsAlgClosed k] {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {s m η : ℝ} {S : PositivePart P s} {y : S.C.S} {J : Marked S m η y}
    {A : Extraction J.v} {R : Tilt J A}

namespace Late
variable (M : Late R)

lemma pulls : Restricts M.φ.ρ S.L M.L := by
  obtain ⟨D,hD,hD'⟩ := M.pos
  have he : (chainMod M.φ.a A.a).f ≫ S.g = M.φ.b.f ≫ M.φ.ρ :=
    (Category.assoc _ _ _).trans M.φ.overBase
  exact transferPullback S.φ.normal M.φ.normal M.φ.normalW S.stein M.contraction _ _ he
    S.neg.1.1 (realCartierOfFactorial M.qfact _) S.pull
    (pullbackComposite A.a M.φ.a _ rfl S.φ.normal A.normal M.φ.normalW _ _ _
      S.neg.1.1 R.pos hD) hD'

lemma nefL : Nef (M.φ.ρ ≫ S.b) M.L :=
  nefOfRestriction S.stein.2.1 M.φ.normal (projectiveCompose M.φ.projective S.projective)
    S.projective M.φ.ρ rfl (Session5.nefOfAmple S.ample) M.pulls

lemma marked : M.φ.ρ M.F.val = y := by
  rw [← M.lift,← Scheme.Hom.comp_apply,← M.φ.overBase,Scheme.Hom.comp_apply,M.mark,
    Scheme.Hom.comp_apply,R.centre,J.marked]

lemma fibreAnti (C : Curve M.φ.Y) (h : ∀ x, M.φ.ρ (C.f x) = y) :
    degree C M.F.divisor ≤ 0 := by
  have hv : C.Vertical M.φ.ρ := fun x z => (h x).trans (h z).symm
  have h₀ := (numericalOfLinear _ M.φ.projective M.φ.normal _ _ M.relative).2 C hv
  have h₁ := degreeOff M.φ.normal M.qfact C (fun x => M.miss _ (h x))
  have h₂ := (nefCurveCriterion _ M.φ.projective M.φ.normal _ M.nef.1).mp M.nef C hv
  rw [sub_zero,← add_assoc,← add_assoc,linearDegree M.φ.normal C _ _ _
    (realCartierOfFactorial M.qfact _) (realCartierOfFactorial M.qfact _),
    linearDegree M.φ.normal C _ _ _ M.nef.1 (realCartierOfFactorial M.qfact _),h₁] at h₀
  linarith

end Late
end BCHM.NV.MovingPlace
end
