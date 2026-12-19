module

public import BCHM.Session4.Support
public import BCHM.Session4.DirRank

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {D K B : Divisor X} {G : Divisor Y} {α : CurveClass X}
  {β : CurveClass Y} {a : Modification Y X}

theorem restrictPull (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hd : RCartier D) (hg : PullsTo a D G) : Restricts a.f D G := by
  obtain ⟨r, c, A, hA, rfl⟩ := hd
  choose F hF _ _ using fun i => pullbackExists hx hy a (A i) (realCartier (hA i))
  exact ⟨r, c, A, F, fun i => Directed.restrict_pull a hy hx (hA i) (hF i), rfl,
    samePullback a hx hy ⟨r,c,A,hA,rfl⟩ hg (pullsSum a Finset.univ c A F (fun i _ => hF i))⟩

theorem negativePrime [IsAlgClosed k] (hx : IsNormal X.S) (hf : QFactorial X)
    (hα : α ∈ Cone π) (he : 0 ≤ D) (hn : α D < 0) : ∃ P : Prime X, α P.divisor < 0 := by
  have h : D = ∑ P ∈ D.support, D P • P.divisor := by
    ext P
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Prime.divisor,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq']
    by_cases hp : P ∈ D.support
    · simp [hp]
    simp [hp, Finsupp.notMem_support_iff.mp hp]
  by_contra! hall
  refine hn.not_ge ?_
  calc
    0 ≤ ∑ P ∈ D.support, D P * α P.divisor := Finset.sum_nonneg fun P _ =>
      mul_nonneg (he P) (hall P)
    _ = α D := (coneSum hx D.support (A := Prime.divisor)
      (fun P => realCartierOfFactorial hf _) D hα).symm.trans (congrArg α h.symm)

theorem pushGenerator [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hd : RCartier D) (h : PullsTo a D G) (hα : α ∈ Cone π) (hp : PushesClass a.f β α)
    {n : ℕ} (hg : RationalGenerator (a.f ≫ π) G n β) : RationalGenerator π D n α := by
  obtain ⟨C, hv, hr, ⟨r, hr', he⟩, hneg, hlen⟩ := hg
  have hn : ∃ x y : C.T.S, a.f (C.f x) ≠ a.f (C.f y) := by
    by_contra! hc
    rw [degreePullConstant a hx hy C hc hd h, neg_zero] at hneg
    exact (lt_irrefl _ hneg)
  let Q := curveImage a C hn
  have hdeg : degree C G = degree Q D := degreePullNonconstant a hx hy C hn hd h
  rw [hdeg] at hneg hlen
  refine ⟨Q, hv, hr, ⟨r, hr', ?_⟩, hneg, hlen⟩
  funext L
  by_cases hl : RCartier L
  · obtain ⟨J, hj, hc, _⟩ := pullbackExists hx hy a L hl
    have hcls := congrFun he J
    simp only [Curve.cls, ite_eq_left hc, Pi.smul_apply, smul_eq_mul,
      hp L J (restrictPull hx hy hl hj), degreePullNonconstant a hx hy C hn hl hj] at hcls
    simpa only [Q, Curve.cls, ite_eq_left hl, Pi.smul_apply, smul_eq_mul] using hcls
  · have hz : α L = 0 := by
      refine closure_minimal (t := {γ : CurveClass X | γ L = 0}) ?_
        (isClosed_eq (continuous_apply L) continuous_const) hα
      rintro _ ⟨m, A, c, _, rfl⟩
      simp [Curve.cls, hl, Finset.sum_apply]
    simp [Curve.cls, hl, hz]

theorem rationalAdjoint (hk : IsCanonical K) (hb : RationalDiv B) : RationalDiv (K+B) := by
  intro P
  obtain ⟨n, _, ω, _, hω⟩ := hk
  obtain ⟨m, hm, _⟩ := hω P
  obtain ⟨q, hq⟩ := hb P
  exact ⟨m + q, by simp [hm, hq]⟩

theorem rationalUpstairs (h : PushesTo a G B) (hb : RationalDiv B)
    (hf : ∀ E, Exceptional a E → G E = 1) : RationalDiv G := by
  intro E
  by_cases he : Order.coheight (a.f E.val) = 1
  · let P : Prime X := ⟨a.f E.val, he⟩
    rw [h P E rfl]
    exact hb P
  · exact ⟨1, by rw [hf _ he, Rat.cast_one]⟩

end BCHM.Session4
end
end
