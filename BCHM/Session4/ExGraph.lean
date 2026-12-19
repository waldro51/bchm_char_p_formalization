module

public import BCHM.Types.Effective
public import BCHM.Session4.ExPullback

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem graphAffine (φ : BirationalContraction π) (D C : Divisor X)
    (E F : Divisor φ.W) (he : GraphDifference φ D E) (hf : GraphDifference φ C F) (t : ℝ) :
    GraphDifference φ (D+t • C) (E+t • F) := by
  obtain ⟨L, A, B, hL, hA, hB, rfl⟩ := he
  obtain ⟨M, U, V, hM, hU, hV, rfl⟩ := hf
  refine ⟨L+t • M, A+t • U, B+t • V, ?_,
    pullbackLinear _ _ _ _ _ hA hU t, pullbackLinear _ _ _ _ _ hB hV t, ?_⟩
  · intro R P Q hP hQ
    simp [hL R P Q hP hQ, hM R P Q hP hQ]
  · module

theorem graphDifferenceExists (hx : IsNormal X.S)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y) (D : Divisor X) (hd : RCartier D) :
    ∃ E : Divisor φ.W, GraphDifference φ D E := by
  obtain ⟨G, hG, _⟩ := transformUnique hx φ D
  obtain ⟨M, hM, _, _⟩ := pullbackExists hx φ.normalW φ.a D hd
  obtain ⟨N, hN, _, _⟩ := pullbackExists φ.normal φ.normalW φ.b G (realCartierOfFactorial hy G)
  exact ⟨M-N, G, M, N, hG, hM, hN, rfl⟩

theorem graphDifferencePush (hx : IsNormal X.S)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y)
    {D : Divisor X} {E : Divisor φ.W} (hd : RCartier D)
    (he : GraphDifference φ D E) : PushesTo φ.b E 0 := by
  obtain ⟨G, M, N, ht, hM, hN, rfl⟩ := he
  have hm := pullPush φ.a hx φ.normalW hd hM
  have hn := pullPush φ.b φ.normal φ.normalW (realCartierOfFactorial hy G) hN
  intro Q P hP
  let R : Prime X := ⟨φ.a.f P.val, φ.noExtraction P (by rw [hP]; exact Q.property)⟩
  have hM' := hm R P rfl
  have hN' := hn Q P hP
  have ht' := ht P R Q rfl hP
  simp only [Finsupp.sub_apply, Finsupp.zero_apply]
  rw [hM', hN', ht', sub_self]

-- @proof eff:comparison | 8973 | hard
/-- On a contraction between Q-factorial models the actual divisor difference
on a fixed graph depends only on the numerical class of the input divisor. -/
theorem graphNumerical [IsAlgClosed k] (hx : IsNormal X.S)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y) (D G : Divisor X)
    (hg' : RCartier G) (h : NumEq π D G)
    (E : Divisor φ.W) (he : GraphDifference φ D E) : GraphDifference φ G E := by
  obtain ⟨F, hg⟩ := graphDifferenceExists hx φ hy G hg' 
  have hdiff : GraphDifference φ (D-G) (E-F) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      graphAffine φ D G E F he hg (-1)
  suffices hzero : E-F = 0 by rwa [sub_eq_zero.mp hzero]
  have hpush := graphDifferencePush hx φ hy h.1 hdiff
  obtain ⟨J, M, N, ht, hM, hN, heq⟩ := hdiff
  have hj := realCartierOfFactorial hy J
  have hmr := pullRCartier φ.a hx φ.normalW h.1 hM
  have hnr := pullRCartier φ.b φ.normal φ.normalW hj hN
  have hr : RCartier (E-F) := heq.symm ▸ Session1.realSub hmr hnr
  have hz (C : Curve φ.W) (hc : C.Vertical φ.b.f) : degree C (E-F) = 0 := by
    have hc' : C.Vertical (φ.a.f ≫ π) := by
      rw [φ.overBase]
      intro x y
      exact congrArg φ.ρ (hc x y)
    have hm := degreePullOfVertical φ.a hx φ.normalW h.1 hM
      (· = 0) rfl h.2 C hc'
    rw [heq, degreeSub φ.normalW C hmr hnr, hm,
      degreePullConstant φ.b φ.normal φ.normalW C hc hj hN, sub_self]
  have hpos : Nef φ.b.f (E-F) :=
    (nefCurveCriterion φ.b.f φ.b.projective φ.normalW _ hr).mpr fun C hc => (hz C hc).ge
  have hrneg : RCartier (-(E-F)) := by simpa only [neg_one_smul] using Session1.realSmul hr (-1)
  have hneg : Nef φ.b.f (-(E-F)) :=
    (nefCurveCriterion φ.b.f φ.b.projective φ.normalW _ hrneg).mpr fun C hc => by
      rw [degreeNeg φ.normalW C hr, hz C hc, neg_zero]
  have hpush' : PushesTo φ.b (-(E-F)) 0 := by
    intro Q P hP
    simp only [Finsupp.neg_apply, hpush Q P hP, Finsupp.zero_apply, neg_zero]
  have hp := negativity φ.b φ.normal φ.normalW _ _ hneg hpush le_rfl
  have hnegneg : Nef φ.b.f (-(-(E-F))) := by simpa only [neg_neg] using hpos
  have hn := negativity φ.b φ.normal φ.normalW _ _ hnegneg hpush' le_rfl
  exact le_antisymm (neg_nonneg.mp hn) hp

/-- Nefness of the transform and nonnegative comparison on source primes
imply nonnegative comparison on the whole graph. -/
theorem graphEffective [IsAlgClosed k] (hx : IsNormal X.S) (hf : QFactorial X)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y)
    (D : Divisor X) (E : Divisor φ.W) (he : GraphDifference φ D E)
    (hn : NefOn φ D) (hs : ∀ P, ¬ Exceptional φ.a P → 0 ≤ E P) : 0 ≤ E := by
  obtain ⟨G, M, N, ht, hM, hN, rfl⟩ := he
  obtain ⟨G', ht', hn'⟩ := hn
  obtain ⟨Q, _, huniq⟩ := transformUnique hx φ D
  have hEq : G' = G := (huniq _ ht').trans (huniq _ ht).symm
  subst G'
  have hd := realCartierOfFactorial hf D
  have hm := pullRCartier φ.a hx φ.normalW hd hM
  have hN' := pullRCartier φ.b φ.normal φ.normalW hn'.1 hN
  have hanti : Nef φ.a.f (-(M-N)) := by
    rw [neg_sub]
    refine (nefCurveCriterion φ.a.f φ.a.projective φ.normalW _ (Session1.realSub hN' hm)).mpr ?_
    intro C hc
    have hc' : C.Vertical (φ.b.f ≫ φ.ρ) := by
      rw [← φ.overBase]
      intro x y
      exact congrArg π (hc x y)
    have hnonneg := (nefCurveCriterion φ.ρ φ.projective φ.normal _ hn'.1).mp hn'
    have hnonneg' := degreePullOfVertical φ.b φ.normal φ.normalW hn'.1 hN
      (0 ≤ ·) le_rfl hnonneg C hc'
    rwa [degreeSub φ.normalW C hN' hm,
      degreePullConstant φ.a hx φ.normalW C hc hd hM, sub_zero]
  obtain ⟨L, hL, _⟩ := pushforwardUnique φ.a hx φ.normalW (M-N)
  have hL' : 0 ≤ L := by
    intro P
    obtain ⟨Q, hQ⟩ := (φ.a.primeOver hx P).exists
    rw [← hL P Q hQ]
    exact hs Q (by simp [Exceptional, hQ, P.property])
  exact negativity φ.a hx φ.normalW _ _ hanti hL hL'

theorem avoidableCoefficient [IsAlgClosed k] (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hf : QFactorial X) (φ : BirationalContraction π)
    (hy : QFactorial φ.Y) (D H : Divisor X) (G : Divisor φ.W)
    (hg : GraphDifference φ D G) (he : 0 ≤ G) (P : Prime X) (E : Prime φ.W)
    (hp : φ.a.f E.val = P.val) (havoid : Avoidable π D H P) : G E = 0 := by
  by_contra hne
  have hpos : 0 < G E := lt_of_le_of_ne (he E) (Ne.symm hne)
  obtain ⟨F, hF⟩ := graphDifferenceExists hx φ hy H (realCartierOfFactorial hf H)
  let ε := G E / (1 + |F E|)
  have hden : 0 < 1 + |F E| := by positivity
  have hε : 0 < ε := div_pos hpos hden
  have hmul : ε * (1 + |F E|) = G E := div_mul_cancel₀ _ hden.ne'
  have hpos' : 0 < (G+ε • F) E := by
    have hm := mul_le_mul_of_nonneg_left (neg_abs_le (F E)) hε.le
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  obtain ⟨M, hM, hlin, hmP⟩ := havoid ε hε
  have hnum : NumEq π M (D+ε • H) := numericalOfLinear π hπ hx _ _ hlin
  have hnum' : NumEq π (D+ε • H) M := by
    have hdiff : D+ε • H-M = -(M-(D+ε • H)) := (neg_sub _ _).symm
    have hC : RCartier (-(M-(D+ε • H))) := by
      simpa only [neg_one_smul] using Session1.realSmul hnum.1 (-1)
    refine ⟨hdiff.symm ▸ hC, fun C hcv => ?_⟩
    rw [hdiff, degreeNeg hx C hnum.1, hnum.2 C hcv, neg_zero]
  have hdiff := graphNumerical hx φ hy (D+ε • H) M (realCartierOfFactorial hf M) hnum' (G+ε • F)
    (graphAffine φ D H G F hg hF ε)
  obtain ⟨M', A, B, ht, ha, hb, hEq⟩ := hdiff
  have heff : 0 ≤ M' := by
    intro Q
    obtain ⟨J, hJ⟩ := (φ.b.primeOver φ.normal Q).exists
    let R : Prime X := ⟨φ.a.f J.val, φ.noExtraction J (by rw [hJ]; exact Q.property)⟩
    exact (ht J R Q rfl hJ).symm ▸ hM R
  have heB := effectivePullback φ.b φ.normal φ.normalW M' B
    (realCartierOfFactorial hy M') heff hb
  have hA := pullPush φ.a hx φ.normalW (realCartierOfFactorial hf M) ha
  have hcoef : (G+ε • F) E = -B E := by
    rw [hEq, Finsupp.sub_apply, hA P E hp, hmP, zero_sub]
  have hb' : 0 ≤ B E := heB E
  linarith [hpos']

end BCHM.Session4
end
end
