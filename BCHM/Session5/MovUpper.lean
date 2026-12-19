module

public import BCHM.Session5.MovCut
public import BCHM.Session5.MovPolar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a moving graph the polarization lies below the pullback of the
perturbed class, up to a real principal sum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W B Z U : Variety k}
variable {ζ : Z.S ⟶ U.S} {π : X.S ⟶ U.S} {P : LimitProblem π ζ}

structure UpperChart (G : Polarized ζ) (M : Divisor Z) where
  D : Divisor G.W
  E : Divisor G.W
  K : Divisor G.W
  hd : Restricts G.a.f M D
  he : Restricts G.b G.L E
  hk : K ∈ principalSpace G.W
  h : 0 ≤ D-E+K

theorem upperChart (S : MovingSequence P) (i : ℕ) :
    Nonempty (UpperChart (S.G i) (P.M+S.t i • P.A)) := by
  let G := S.G i
  let T := S.T i
  obtain ⟨W,a,hw,⟨A⟩,-⟩ := ComparisonStage.triple S i i i
  have hc := A.contraction hw
  obtain ⟨E,E',hE,hE',h₁⟩ := A.pullsFromGraph hw (Modification.identity G.W)
    hc (Category.comp_id _)
  have hE : ProperRestriction G.b G.L E := by
    change ProperRestriction (𝟙 _ ≫ G.b) _ _ at hE
    rwa [Category.id_comp] at hE
  have hz := P.contraction.2.1
  have hM := realAdd P.pseudo.1 (realSmul (realCartier P.ample.1) (S.t i))
  obtain ⟨D,hD,hDp⟩ := properExists (Resolution.surjective G.a) hz hM
  obtain ⟨D',_,hd⟩ := properExists hc.2.2.1 hc.2.1 hD
  have hd' := properComposition (Resolution.surjective G.a) hc.2.2.1 hz hc.2.1 hDp hd
  rw [A.source] at hd'
  have hF := realCartierOfFactorial P.qfact (P.D+S.t i • P.H)
  obtain ⟨F,hF',_,_⟩ := pullbackExists P.normal hw a _ hF
  have he : A.part ≤ F := nonPositiveRefinement T.φ P.normal a A.b hw A.c A.over hF
    T.neg.1 hF' (pullbackLinear A.b _ _ _ _ A.pulls.1 A.pulls.2 (S.t i))
  let J := (F-D')-(A.part-E')
  have hJ : J ∈ principalSpace W := (principalSpace _).sub_mem
    (framedPullback a hw P.contraction P.normal (restrictLinear P.pull P.pullH _) hF hF' hd') h₁
  have hhor (Q : Prime W) (hq : A.r Q.val = genericPoint G.W.S) : 0 ≤ J Q := by
    have h₂ := properHorizontal hc.2.2.1 hd Q hq
    have h₃ := properHorizontal hc.2.2.1 hE' Q hq
    simpa [J,Finsupp.sub_apply,h₂,h₃] using (sub_nonneg.mpr he : 0 ≤ F-A.part) Q
  obtain ⟨K,hK,hK'⟩ := principalDescends hc hw hJ hhor
  have hnon : 0 ≤ D-E+K := by
    apply properReflects hc.2.2.1 hc.2.1 hw (properAdd (properSub hd hE') hK')
    rw [show D'-E'+J = F-A.part by unfold J; abel]
    exact sub_nonneg.mpr he
  exact ⟨⟨D,E,K,properToRestricts (Resolution.surjective G.a) hz hDp,
    properToRestricts (f := G.b) (bSurj (S.map i)) G.normalY hE,hK,hnon⟩⟩

def UpperGood (S : MovingSequence P) (z : Z.S) : Prop :=
  ∀ i, IsoAt (S.G i).a.f z ∧ ∃ M : UpperChart (S.G i) (P.M + S.t i • P.A),
    ∃ V : Z.S.Opens, z ∈ V ∧ ∀ r, (S.G i).a.f r ∈ V → r ∉ support (M.D-M.E+M.K)

theorem upperGood (S : MovingSequence P) : VeryGeneral Z (UpperGood S) := by
  apply VeryGeneral.forallNat
  intro i
  obtain ⟨M⟩ := upperChart S i
  let a := (S.G i).a
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨O,hO,hi⟩ := isoOpenOfBirational a.f a.birational
  have hc := BPF.isClosedDivisorSupport (M.D-M.E+M.K)
  have hη : genericPoint (S.G i).W.S ∉ support (M.D-M.E+M.K) := by
    intro h
    obtain ⟨Q,_,hq⟩ := Set.mem_iUnion₂.mp h
    have e := ((specializes_iff_mem_closure.mpr hq).antisymm (genericPoint_specializes _)).eq
    have hQ := Q.property
    rw [e,show Order.coheight (genericPoint (S.G i).W.S) = 0 from Order.coheight_top _] at hQ
    exact zero_ne_one hQ
  obtain ⟨V,hV,hv⟩ := lowerOpen a ⟨_,hc.isOpen_compl⟩ hη
  exact ((VeryGeneral.ofOpen O hO).inter (VeryGeneral.ofOpen V ⟨_,hV⟩)).imp
    fun z hz => ⟨⟨O,hz.1,hi⟩,M,V,hz.2,hv⟩

theorem onUpper {G : Polarized ζ} {M : Divisor Z}
    (hζ : ProjectiveOver ζ) (hz : IsNormal Z.S)
    (f : B.S ⟶ Z.S) (hf : f ≫ Z.toSpec = B.toSpec)
    (hb : IsNormal B.S) (hw : IsNormal W.S)
    (A : UpperChart G M) (a : Modification W B) (g : W.S ⟶ G.W.S)
    (hg : g ≫ G.W.toSpec = W.toSpec) (h : g ≫ G.a.f = a.f ≫ f)
    (hu : g (genericPoint W.S) ∉ support (A.D-A.E+A.K))
    {J : Divisor B} (hJ : Restricts f M J) {L E : Divisor W} (hL : PullsTo a J L)
    (hE : Restricts (g ≫ G.b) G.L E) :
    ∃ F : Divisor W, 0 ≤ F ∧ RCartier F ∧
      ∀ C : Curve W, degree C F = degree C L - degree C E := by
  have hd := restrictionReal A.hd
  have he := restrictionReal A.he
  obtain ⟨F,hF,hF'⟩ := effectiveOnOpen G.normal hw
    (realAdd (realSub hd he) (principalReal A.hk)) A.h hu
  refine ⟨F,hF',restrictionReal hF,fun C => ?_⟩
  have h₁ := mapDegSquare hw G.normal G.normalY hg (bOverK hζ G) A.he hE C
  have h₂ : mapDeg C (C.f ≫ g) A.D = degree C L := by
    have hcg : (C.f ≫ g) ≫ G.W.toSpec = C.T.toSpec := by rw [Category.assoc,hg,C.overK]
    have hca : (C.f ≫ a.f) ≫ B.toSpec = C.T.toSpec := by rw [Category.assoc,a.projective.2,C.overK]
    change _ = mapDeg C C.f L
    rw [mapDegRestriction hw G.normal hz C hcg G.a.projective.2 A.hd,
      mapDegPull hw hw hb C C.overK (restrictionReal hJ) hL,
      mapDegRestriction hw hb hz C hca hf hJ,Category.assoc,Category.assoc,h]
  have hF' : Restricts g (A.D-(A.E+(0:ℝ) • A.D)+A.K) F := by simpa using hF
  simpa only [h₁,h₂,zero_mul,add_zero] using
    mapDegDifference hw G.normal hg he hd hd A.hk 0 hF' C

end BCHM.NV.MovingJet
end

/-! Positive top powers on moving graphs imply bigness of the limiting
divisor on each very general normalized fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
open BB Session1 MovingTop Growth
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W Z B U : Variety k} {n : ℕ}
variable {ζ : Z.S ⟶ U.S} {π : X.S ⟶ U.S} {P : LimitProblem π ζ}

theorem volumeUpper (a : Modification W B) (hb : IsNormal B.S) (hp : IsHProjective B.toSpec)
    (hw : IsNormal W.S) (hd : topologicalKrullDim B.S = ↑(n+1:ℕ))
    (I : IntersectionForm W (n+1)) {J : Divisor B} {L E F : Divisor W}
    (hL : PullsTo a J L) (hr : RCartier L) (hE : AbsNef E) (hf : RCartier F)
    (hF : 0 ≤ F) (he : ∀ C : Curve W, degree C F = degree C L - degree C E) :
    I.value (fun _ => E) ≤ ((n+1).factorial : ℝ) * vol (n+1) J := by
  have hEq (C : Curve W) : degree C (L-F) = degree C E := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ F,linearDegree hw C _ _ _ hr hf,he C]
    ring
  have hn : AbsNef (L-F) := ⟨realSub hr hf,fun C => (hE.2 C).trans_eq (hEq C).symm⟩
  obtain ⟨hwp,_⟩ := modelData a hp hd
  rw [← equalNefTop hw hwp I hE hn hEq]
  obtain ⟨A,ha⟩ := ampleWitness hw hwp
  obtain ⟨hf',h₁,h₂⟩ := geometricInput hb hp hd
  have h₃ := (converges h₂ h₁ J).const_mul ((n+1).factorial : ℝ)
  apply le_of_tendsto_of_tendsto (absGrowth (Nat.zero_lt_succ _) hw hwp I ha hn) h₃
  filter_upwards with m
  have h₄ : PullsTo a (m • J) (m • L) := by
    simpa only [Nat.cast_smul_eq_nsmul] using Session4.pullsSmul a hL (m:ℝ)
  have h₅ : hZero (m • (L-F)) ≤ hZero (m • J) :=
    hZero_push_le hb hw hf' a h₄ (smul_le_smul_of_nonneg_left (sub_le_self _ hF) (Nat.zero_le _))
  change _ ≤ ((n+1).factorial : ℝ) * ((hZero (m • J) : ℝ) / (m:ℝ)^(n+1))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h₅) (Nat.cast_nonneg _)) (by positivity)

theorem bigOnModel (S : MovingSequence P)
    (f : B.S ⟶ Z.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ Z.toSpec = B.toSpec)
    (hc : ∀ x y, ζ (f x) = ζ (f y))
    (hb : IsNormal B.S) (hp : IsHProjective B.toSpec)
    (hd : topologicalKrullDim B.S = ↑(n+1:ℕ))
    (x : B.S) (hx : IsClosed ({x} : Set B.S)) (hη : genericPoint B.S ≠ x)
    (hz : IsClosed ({f x} : Set Z.S)) (hu : UpperGood S (f x))
    {M H : Divisor B} (hM : Restricts f P.M M) (hH : Restricts f P.A H)
    (b : ℝ) (hb' : 0 < b)
    (hs : ∀ᶠ i in atTop, ∀ C : Curve Z, C.Vertical ζ → Meets C (f x) →
      ∀ m, pointOrder C (f x) m → ∀ d, GraphDegree (S.G i) C d → b*m < d) :
    ∃ μ, IsVolume B (n+1) μ ∧ 0 < μ M := by
  obtain ⟨v,hv,hbound⟩ := seshadriTop hb hp hd x hx hη
  let μ := fun D : Divisor B => ((n+1).factorial : ℝ) * vol (n+1) D
  have hμ : IsVolume B (n+1) μ := volumeSpec (Nat.zero_lt_succ _) hb hp hd
  refine ⟨μ,hμ,lt_of_lt_of_le (show 0 < b^(n+1)*v by positivity) ?_⟩
  have hu' := (volumeAlong hμ (restrictionReal hM) (restrictionReal hH)).continuousAt.tendsto.comp
    S.tends
  suffices h' : ∀ᶠ i in atTop, b^(n+1)*v ≤ μ (M + S.t i • H) by
    simpa only [zero_smul,add_zero] using ge_of_tendsto hu' h'
  filter_upwards [hs] with i hi
  obtain ⟨⟨O,hO,hiso⟩,A,V,hV,hV'⟩ := hu i
  have hη' : f (genericPoint B.S) ⤳ f x := (genericPoint_specializes x).map f.continuous
  let G := S.G i
  obtain ⟨W,r,q,hw,hq,hcomp,hreg⟩ := strictModel hb f hf G.a O (hη'.mem_open O.isOpen hO)
  obtain ⟨w,hw'⟩ := Resolution.surjective r x
  obtain ⟨h₁,h₂⟩ := hreg w (by rwa [hw'])
  obtain ⟨hpW,hdW⟩ := modelData r hp hd
  obtain ⟨I⟩ := intersectionExists hw hpW (n+1) hdW
  have h₃ : (q ≫ G.b) ≫ G.Y.toSpec = W.toSpec := by rw [Category.assoc,bOverK P.base,hq]
  have h₄ : ∀ u v, G.ρ ((q ≫ G.b) u) = G.ρ ((q ≫ G.b) v) := by
    intro u v
    change ((q ≫ G.b) ≫ G.ρ) u = ((q ≫ G.b) ≫ G.ρ) v
    rw [Category.assoc,G.compatible,← Category.assoc,hcomp,Category.assoc]
    exact hc _ _
  obtain ⟨E,hE,_,he⟩ := systemPull hw G.normalY h₃ h₄ G.ample
  have hdeg := seshadriDegree P.base P.contraction.2.1 G f hf hc hb r hw q hcomp hE w h₂
    (by rwa [hw']) (by rw [hw']; exact ⟨O,hO,hiso⟩) hb' (by rw [hw']; exact hi)
  have h₅ : AbsNef (b⁻¹ • E) := by
    refine ⟨realSmul he.1 _,fun C => ?_⟩
    rw [degree_smul hw C he.1]
    exact mul_nonneg (inv_pos.mpr hb').le (he.2 C)
  have h₆ := hbound W r w hw' h₁ (fun y hy => h₂ y (hy.trans hw'.symm)) hw _ I h₅ hdeg
  rw [scale I he.1, inv_pow, le_inv_mul_iff₀ (by positivity)] at h₆
  have hηq : q (genericPoint W.S) ∉ support (A.D-A.E+A.K) := by
    apply hV'
    change (q ≫ G.a.f) (genericPoint W.S) ∈ V
    rw [hcomp]
    exact (genericPoint_specializes w).mem_open ((r.f ≫ f) ⁻¹ᵁ V).isOpen
      (show f (r.f w) ∈ V by rwa [hw'])
  have hJ := restrictLinear hM hH (S.t i)
  obtain ⟨L,hL,hr,_⟩ := pullbackExists hb hw r _ (restrictionReal hJ)
  obtain ⟨F,hF,hF',h⟩ := onUpper P.base P.contraction.2.1 f hf hb hw A r q hq hcomp hηq hJ hL hE
  exact h₆.trans (volumeUpper r hb hp hw hd I hL hr he hF' hF h)

end BCHM.NV.MovingJet
end
