module

public import BCHM.Session4.Negativity
public import BCHM.Session4.Lower
public import BCHM.Session4.DirRank
public import BCHM.Session5.Vertices
public import BCHM.Session5.Ample
public import BCHM.Session1.FrameRelations
public import BCHM.Types.BasePointFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X Y : Variety k} {a : Modification X Y}
  {P Q : Prime X} {D F : Divisor X}

private theorem primePush (he : Exceptional a P) : PushesTo a P.divisor 0 := by
  intro R E hE
  have hne : P ≠ E := by
    rintro rfl
    exact he (hE.symm ▸ R.property)
  simp [Prime.divisor,hne]

private theorem primeRat (P : Prime X) : RationalDiv P.divisor := by
  intro Q
  by_cases h : P = Q
  · exact ⟨1,by simp [Prime.divisor,h]⟩
  exact ⟨0,by simp [Prime.divisor,h]⟩

private theorem liftDivisor (a : Modification X Y) (hy : IsNormal Y.S)
    (G : Divisor Y) (hG : IntegralDiv G) :
    ∃ F, PushesTo a F G ∧ RationalDiv F := by
  choose E he using fun R => (a.primeOver hy R).exists
  have hi : Function.Injective E := fun R S h => Subtype.ext
    ((he R).symm.trans ((congrArg (fun J : Prime X => a.f J.val) h).trans (he S)))
  refine ⟨G.mapDomain E,fun R J h => ?_,fun J => ?_⟩
  · rw [(a.primeOver hy R).unique h (he R),Finsupp.mapDomain_apply_of_injective hi]
  · by_cases hr : J ∈ Set.range E
    · obtain ⟨R,rfl⟩ := hr
      obtain ⟨m,hm⟩ := hG R
      exact ⟨m,by rw [Finsupp.mapDomain_apply_of_injective hi,hm,Rat.cast_intCast]⟩
    exact ⟨0,by rw [Finsupp.mapDomain_of_notMem_range _ _ hr,Rat.cast_zero]⟩

/-- A Cartier divisor upstairs restricting from the target pushes to a Cartier
divisor there, since changing a rational frame contributes a principal divisor. -/
private theorem pushRestriction (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {M R : Divisor Y} (hr : RestrictsCartier a.f M D) (hp : PushesTo a D R) : Cartier R := by
  obtain ⟨G,hG,_,hG'⟩ := pullbackExists hy hx a M (realCartier hr.1)
  have hr' := Directed.restrict_pull a hx hy hr.1 hG
  have hdiff : RestrictsCartier a.f 0 (D-G) := by
    simpa only [sub_eq_add_neg,add_neg_cancel] using restrict_add hr (restrict_neg hr')
  obtain ⟨t,ht⟩ := restrict_principal hy hdiff
  have hlin : Principal (R-M) (a.pull.symm t) := by
    refine ⟨(map_ne_zero_iff _ a.pull.symm.injective).mpr ht.1,fun S => ?_⟩
    obtain ⟨E,hE⟩ := (a.primeOver hy S).exists
    rw [Finsupp.sub_apply,← hp S E hE,← hG' S E hE,← Finsupp.sub_apply,ht.2,
      ← a.ord_pull hy hx E S hE,a.pull.apply_symm_apply]
  have hc : Cartier (R-M) := fun x => ⟨⊤,_,trivial,hlin.1,fun S _ => hlin.2 S⟩
  simpa using cartier_add hc hr.1

private theorem pushQPulled (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {M R : Divisor Y} (hr : BPF.QPull a.f D M) (hp : PushesTo a D R) : QCartier R := by
  obtain ⟨m,G,hm,hG,t,ht⟩ := hr
  obtain ⟨B,hB,_⟩ := pushforwardUnique a hy hx G
  have hlin : Principal (m • R - B) (a.pull.symm t) := by
    refine ⟨(map_ne_zero_iff _ a.pull.symm.injective).mpr ht.1,fun S => ?_⟩
    obtain ⟨E,hE⟩ := (a.primeOver hy S).exists
    rw [Finsupp.sub_apply,Finsupp.smul_apply,← hp S E hE,← hB S E hE,← Finsupp.smul_apply,
      ← Finsupp.sub_apply,ht.2,← a.ord_pull hy hx E S hE,a.pull.apply_symm_apply]
  have hc : Cartier (m • R - B) := fun x => ⟨⊤,_,trivial,hlin.1,fun S _ => hlin.2 S⟩
  exact ⟨m,hm,by simpa using cartier_add hc (pushRestriction hx hy hG hB)⟩

variable [IsAlgClosed k]

private theorem degreeProportional (hx : IsNormal X.S) (hr : RankOne a.f)
    (hD : RCartier D) (hF : RCartier F) (C : Curve X) (hc : C.Vertical a.f)
    (T : Curve X) (ht : T.Vertical a.f) :
    degree C D * degree T F = degree C F * degree T D := by
  obtain ⟨H,hH,_,h⟩ := hr
  have formula (J : Divisor X) (hJ : RCartier J) :
      ∃ s : ℝ, ∀ R : Curve X, R.Vertical a.f → degree R J = s * degree R H := by
    obtain ⟨s,_,hs⟩ := h J hJ
    refine ⟨s,fun R hv => ?_⟩
    have he := hs R hv
    rwa [degreeSub hx R hJ (realSmul hH _),degree_smul hx R hH,sub_eq_zero] at he
  obtain ⟨s,hs⟩ := formula D hD
  obtain ⟨t,ht'⟩ := formula F hF
  rw [hs C hc,hs T ht,ht' C hc,ht' T ht]
  ring

private theorem negativeTest (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (hp : Exceptional a P) : ∃ C : Curve X, C.Vertical a.f ∧
      degree C P.divisor < 0 := by
  by_contra! h
  have hn := (nefCurveCriterion a.f a.projective hx _ (realCartierOfFactorial hf _)).mpr h
  have hle := nefNonpositive a hy hx hn (fun R E he => (primePush hp R E he).le)
  have := hle P
  simp [Prime.divisor] at this
  exact one_pos.not_ge this

theorem uniqueExceptional (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (hr : RankOne a.f) (hp : Exceptional a P) (hq : Exceptional a Q) :
    Q = P := by
  obtain ⟨C,hc,hneg⟩ := negativeTest hx hy hf hp
  let s := degree C Q.divisor / degree C P.divisor
  let F := Q.divisor - s • P.divisor
  have hrP := realCartierOfFactorial hf P.divisor
  have hrQ := realCartierOfFactorial hf Q.divisor
  have hn : Nef a.f F := by
    refine (nefCurveCriterion a.f a.projective hx _ (realCartierOfFactorial hf _)).mpr fun T ht => ?_
    dsimp only [F,s]
    rw [degreeSub hx _ hrQ (realSmul hrP _),degree_smul hx T hrP,div_mul_eq_mul_div,
      degreeProportional hx hr hrQ hrP C hc T ht,mul_div_cancel_left₀ _ hneg.ne,sub_self]
  have hle := nefNonpositive a hy hx hn fun R E he => by
    simp [F,primePush hq R E he,primePush hp R E he]
  by_contra hne
  have h := hle Q
  simp [F,Prime.divisor,Ne.symm hne] at h
  exact one_pos.not_ge h

theorem factorialTarget (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (hr : RankOne a.f) (hp : Exceptional a P)
    (hd : ∀ D, QCartier D → NumEq a.f D 0 → ∃ M, QCartier M ∧ BPF.QPull a.f D M) :
    QFactorial Y := by
  intro G hG
  obtain ⟨F,hF,hFr⟩ := liftDivisor a hy G hG
  obtain ⟨C,hc,hneg⟩ := negativeTest hx hy hf hp
  obtain ⟨s,hs⟩ := Session5.ratDegree hx hf hFr C
  obtain ⟨t,ht⟩ := Session5.ratDegree hx hf (primeRat P) C
  let D := F - ((s/t : ℚ) : ℝ) • P.divisor
  have hD : RationalDiv D := by
    intro R
    obtain ⟨u,hu⟩ := hFr R
    obtain ⟨v,hv⟩ := primeRat P R
    exact ⟨u-s/t*v,by simp [D,hu,hv]⟩
  have hrP := realCartierOfFactorial hf P.divisor
  have hrF := realCartierOfFactorial hf F
  have hn : NumEq a.f D 0 := by
    rw [NumEq,sub_zero]
    refine ⟨realCartierOfFactorial hf D,fun T hT => ?_⟩
    dsimp only [D]
    rw [degreeSub hx T hrF (realSmul hrP _),degree_smul hx T hrP,Rat.cast_div,← hs,← ht,
      div_mul_eq_mul_div,degreeProportional hx hr hrF hrP C hc T hT,
      mul_div_cancel_left₀ _ hneg.ne,sub_self]
  obtain ⟨M,_,hM⟩ := hd D (Session5.qcOfRat hf hD) hn
  exact pushQPulled hx hy hM fun R E he => by simp [D,hF R E he,primePush hp R E he]

end BCHM.Session4
end
end
