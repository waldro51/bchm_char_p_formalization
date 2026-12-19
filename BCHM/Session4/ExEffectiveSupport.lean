module

public import BCHM.Types.Directed
import BCHM.Session4.DirSupport
import BCHM.Session4.DirSNC
import BCHM.Session4.ExStepGeometry
import BCHM.Session4.ExPullback
import BCHM.Session5.DesModels
import BCHM.Session5.MovContractions

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X Z U : Variety k} {π : X.S ⟶ U.S}

/-- A negative ray for an adjoint with effective floor representative
is negative on one of the floor primes. -/
theorem floorRayOfEffectiveSupport [IsAlgClosed k] (hx : IsNormal X.S) (hfac : QFactorial X)
    (D B N : Divisor X) (hD : RCartier D) (hn : 0 ≤ N) (hnum : NumEq π D N)
    (hunit : ∀ P, N P ≠ 0 → B P = 1) (α : CurveClass X) (hα : Extremal π α)
    (hn' : α D < 0) : ∃ P, B P = 1 ∧ α P.divisor < 0 := by
  have hreal := realCartierOfFactorial hfac
  have heq := Session1.cone_eq hD (hreal N)
    (fun Z hZ => Session1.degree_eq hx hD (hreal N) hnum hZ) hα.1
  have hNneg : α N < 0 := heq ▸ hn'
  by_contra! hnone
  have hs : ∀ F : Finset (Prime X), F ⊆ N.support → 0 ≤ α (∑ P ∈ F, N P • P.divisor) := by
    intro F hF
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz := Session1.cone_linear hx (Session1.realZero (X := X)) Session1.realZero 1 hα.1
      have hzero : α 0 = 0 := by simpa using hz.symm
      rw [hzero]
    | @insert P F hP ih =>
      rw [Finset.sum_insert hP, add_comm, Session1.cone_linear hx (hreal _) (hreal _) _ hα.1]
      exact add_nonneg (ih fun Q hQ => hF (Finset.mem_insert_of_mem hQ)) <|
        mul_nonneg (hn P) (hnone P (hunit P (Finsupp.mem_support_iff.mp (hF (Finset.mem_insert_self _ _)))))
  have hsum : ∑ P ∈ N.support, N P • P.divisor = N := by
    simpa only [Finsupp.sum, Prime.divisor, Finsupp.smul_single_one] using Finsupp.sum_single N
  exact (not_lt_of_ge (hsum ▸ hs _ (fun _ hP => hP))) hNneg

/-- In a birational contraction negative on the adjoint, any lost prime
occurs in an effective numerical representative. -/
theorem contractedPrimeInRepresentative [IsAlgClosed k] (f : Modification X Z)
    (hf : Contraction f.f) (hx : IsNormal X.S) (hfac : QFactorial X)
    (q : Z.S ⟶ U.S) (hq : f.f ≫ q = π) {D N : Divisor X}
    (hNeg : Ample f.f (-D)) (hn : 0 ≤ N) (hnum : NumEq π D N)
    (P : Prime X) (hP : Exceptional f P) : 0 < N P := by
  by_contra! hnP
  have hzero : N P = 0 := hnP.antisymm (hn P)
  have hreal := realCartierOfFactorial hfac
  have ha : Ample f.f (-N) := by
    apply (ampleConeCriterion _ f.projective hx _ (hreal (-N))).mpr
    intro α hα hα₀
    have heq (C : Curve X) (hC : C.Vertical f.f) : degree C (-N) = degree C (-D) := by
      have hC' : C.Vertical π := by
        rw [← hq]
        exact fun x y => congrArg q (hC x y)
      rw [degreeNeg hx C (hreal N),degreeNeg hx C (hreal D),
        Session1.degree_eq hx (hreal D) (hreal N) hnum hC']
    rw [Session1.cone_eq (hreal (-N)) (hreal (-D)) heq hα]
    exact (ampleConeCriterion _ f.projective hx _ (hreal (-D))).mp hNeg α hα hα₀
  let a := Modification.identity X
  let g := Modification.identity Z
  have hcomm : a.f ≫ f.f = f.f ≫ g.f := by
    change 𝟙 _ ≫ f.f = f.f ≫ 𝟙 _
    simp
  obtain ⟨L,hL,_,_⟩ := pullbackExists hx hx a N (hreal N)
  have hL' : L = N := by
    ext E
    exact identityCoeff _ _ (hL E)
  have hNN : PullsTo a N N := hL' ▸ hL
  have hg := NV.contractionOfModification g hf.2.1
  have hAmpleZero : Ample g.f (0 : Divisor Z) := Scaling.ample_id hf.2.1 Session1.realZero
  have hIso : IsoAt f.f (f.f P.val) := (Directed.isoOfZeroOnGraph a f f g hcomm hx hf.2.1 hx hf hg
    ha hAmpleZero hNN (NV.pullsZero f) hn P (by simpa using hzero.symm)).1
  haveI : IsIso (f.f.stalkMap P.val) := Directed.iso_stalk f P.val hIso
  have he := ringKrullDim_eq_of_ringEquiv (asIso (f.f.stalkMap P.val)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,P.property] at he
  exact hP (WithBot.coe_injective he)

end BCHM.Session4
end
end
