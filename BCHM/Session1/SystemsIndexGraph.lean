module

public import BCHM.Session1.SystemsIndexRows
public import BCHM.Intersection
import BCHM.Session1.Small
import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsPrimitive
import BCHM.Numerical
import BCHM.Session3.ValRegular
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import Mathlib.Tactic.Ring
/-! Numerical comparison on a common graph, including cases where
a birational map extracts divisors in both directions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T : Variety k}
    {a : Modification T X} {D : Divisor X} {G : Divisor T}

private def base (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private local instance baseSingleton : Subsingleton (base k).S :=
  inferInstanceAs (Subsingleton (Spec (.of k)))

private theorem degree_pull (hx : IsNormal X.S) (ht : IsNormal T.S)
    (hd : RCartier D) (hg : RCartier G) (hr : Restricts a.f D G)
    (h : AbsTrivial D) : AbsTrivial G := by
  refine ⟨hg,fun C => ?_⟩
  have hv : C.Vertical (U := base k) (a.f ≫ X.toSpec) := fun _ _ => Subsingleton.elim _ _
  obtain ⟨α,hα,he⟩ := push_curve_class (U := base k) (π := X.toSpec) hx ht a.projective C hv
  have hz : α 0 = 0 := by simpa using cone_linear hx realZero realZero 1 hα
  have eh := he D G hr
  rw [Curve.cls,if_pos hg,cone_eq hd realZero
    (fun E _ => (h.2 E).trans (degree_zero hx E).symm) hα,hz] at eh
  exact eh

theorem pull_trivial (hx : IsNormal X.S) (ht : IsNormal T.S)
    (h : AbsTrivial D) (hp : PullsTo a D G) : AbsTrivial G := by
  obtain ⟨G',hp',hr,hg⟩ := pull_representative a hx h.1
  have he : G' = G := Finsupp.ext fun P => (hp' P).unique (hp P) hx
  exact he ▸ degree_pull hx ht h.1 hg hr h

private theorem vertical_pull (hx : IsNormal X.S) (ht : IsNormal T.S)
    (hd : RCartier D) (hg : RCartier G) (hr : Restricts a.f D G)
    (C : Curve T) (hC : C.Vertical a.f) : degree C G = 0 := by
  obtain ⟨α,hα,he⟩ := push_curve_class (π := 𝟙 X.S) hx ht a.projective C (by simpa using hC)
  have hz : α 0 = 0 := by simpa using cone_linear hx realZero realZero 1 hα
  have eh := he D G hr
  have hn (E : Curve X) (h : E.Vertical (𝟙 X.S)) : degree E D = degree E 0 := by
    obtain ⟨x,y,hxy⟩ := E.nonconstant
    exact (hxy (h x y)).elim
  rw [Curve.cls,if_pos hg,cone_eq hd realZero hn hα,hz] at eh
  exact eh

private theorem agree (hx : IsNormal X.S) (ht : IsNormal T.S) {F : Divisor T}
    (hg : RCartier G) (hf : RCartier F) (pg : PushesTo a G D) (pf : PushesTo a F D)
    (hg0 : ∀ C : Curve T, C.Vertical a.f → degree C G = 0)
    (hf0 : ∀ C : Curve T, C.Vertical a.f → degree C F = 0) : G ≤ F := by
  apply sub_nonneg.mp
  apply negativity a hx ht _ 0 _ _ le_rfl
  · rw [neg_sub]
    apply (nefCurveCriterion a.f a.projective ht _ (realSub hg hf)).mpr
    intro C hC
    have h : degree C (G-F) = 0 := by
      simpa only [neg_one_smul,← sub_eq_add_neg,hg0 C hC,hf0 C hC,mul_zero,add_zero] using
        linearDegree ht C G F (-1) hg hf
    exact h.ge
  · intro P E hE
    rw [Finsupp.sub_apply,pf P E hE,pg P E hE,sub_self,Finsupp.zero_apply]

theorem push_trivial (hx : IsNormal X.S) (ht : IsNormal T.S)
    (hX : IsHProjective X.toSpec) (hd : RCartier D)
    (h : AbsTrivial G) (hp : PushesTo a G D) : AbsTrivial D ∧ PullsTo a D G := by
  obtain ⟨F,hp',hr,hf⟩ := pull_representative a hx hd
  have he : G = F := by
    have hf' := hp'.pushesTo hx ht
    have hz := vertical_pull hx ht hd hf hr
    exact le_antisymm (agree hx ht h.1 hf hp hf' (fun C _ => h.2 C) hz)
      (agree hx ht hf h.1 hf' hp hz (fun C _ => h.2 C))
  subst F
  refine ⟨⟨hd,fun C => ?_⟩,hp'⟩
  have hπ : ProjectiveOver (X := X) (U := base k) X.toSpec := ⟨hX,Category.comp_id _⟩
  have hv : C.Vertical (U := base k) X.toSpec := fun _ _ => Subsingleton.elim _ _
  have hC := curve_mem hv
  unfold Cone at hC
  rw [← Set.range_eq_univ.mpr (Resolution.surjective a)] at hC
  obtain ⟨β,hβ,hβ'⟩ := pushClosedCone (U := base k) hx ht X.toSpec hπ a.f a.projective C.cls hC
  have hz : β 0 = 0 := by simpa using cone_linear ht realZero realZero 1 hβ
  have e := hβ' _ _ hr
  rw [Curve.cls,if_pos hd,cone_eq hf realZero
    (fun E _ => (h.2 E).trans (degree_zero ht E).symm) hβ,hz] at e
  exact e.symm

variable {b : Modification T W} {L : Divisor W}

omit [IsAlgClosed k] in
theorem pull_map (hw : Graphs.Regular W) (ht : IsNormal T.S) (b : Modification T W) :
    ∃ f : Divisor W →ₗ[ℝ] Divisor T, ∀ L, PullsTo b L (f L) := by
  choose f hf _ _ using fun L => pullbackExists hw.normal ht b L (hw.realCartier L)
  refine ⟨⟨⟨f,fun L M => ?_⟩,fun r L => ?_⟩,hf⟩
  · refine Finsupp.ext fun P => ?_
    exact (hf _ P).unique (coeffAdd (hf L P) (hf M P)) hw.normal
  · refine Finsupp.ext fun P => ?_
    exact (hf _ P).unique (coeffSmul (hf L P) r) hw.normal

omit [IsAlgClosed k] in
theorem integral_pull (hw : Graphs.Regular W) (hp : PullsTo b L G)
    (hL : IntegralDiv L) : IntegralDiv G := by
  intro P
  obtain ⟨V,f,hV,he⟩ := hw.integralCartier L hL (b.f P.val)
  exact ⟨_,(hp P).unique ((show EquationOn L V f from he).pullCoeff b P hV) hw.normal⟩

omit [IsAlgClosed k] in
private theorem lift_integral (hx : IsNormal X.S) (ht : IsNormal T.S)
    (a : Modification T X) (hd : RCartier D) (hi : IntegralDiv D) :
    ∃ S : Divisor T, IntegralDiv S ∧ PushesTo a S D := by
  obtain ⟨F,_,_,hF⟩ := pullbackExists hx ht a D hd
  let g (x : ℝ) : ℝ := (⌊x⌋ : ℝ)
  refine ⟨F.mapRange g (by simp [g]),fun Q => ?_,fun P Q hQ => ?_⟩
  · exact ⟨_,by rw [Finsupp.mapRange_apply]⟩
  · obtain ⟨d,he⟩ := hi P
    rw [Finsupp.mapRange_apply,hF P Q hQ,he]
    simp [g]

omit [IsAlgClosed k] in
theorem integral_push (hw : IsNormal W.S) (hp : PushesTo b G L)
    (hi : IntegralDiv G) : IntegralDiv L := by
  intro P
  obtain ⟨Q,hQ,_⟩ := b.primeOver hw P
  rw [← hp P Q hQ]
  exact hi Q

omit [IsAlgClosed k] in
private theorem decompose {E : Finset (Prime W)}
    (h : ∀ P : Prime W, P ∉ E → L P = 0) :
    ∃ c : E → ℝ, L = ∑ i, c i • i.val.divisor := by
  refine ⟨fun i => L i.val,?_⟩
  ext P
  rw [Finsupp.finsetSum_apply]
  by_cases he : P ∈ E
  · rw [Finset.sum_eq_single (⟨P,he⟩ : E)]
    · simp [Prime.divisor]
    · intro i _ hi
      simp [Prime.divisor,show i.val ≠ P from fun eq => hi (Subtype.ext eq),
        show P ≠ i.val from fun eq => hi (Subtype.ext eq.symm)]
    · simp
  rw [h P he]
  symm
  apply Finset.sum_eq_zero
  intro i _
  have hne : i.val ≠ P := fun eq => he (eq ▸ i.property)
  simp [Prime.divisor,hne,Ne.symm hne]

/-- The exceptional set consists of precisely those primes of W
whose underlying valuation is exceptional over X. -/
def ExceptionalSet (a : Modification T X) (b : Modification T W)
    (E : Finset (Prime W)) : Prop :=
  ∀ (P : Prime W) (Q : Prime T), b.f Q.val = P.val → (P ∈ E ↔ Exceptional a Q)

/-- Variations of a primitive representative are recorded on the
regular model as an integral part and real exceptional coefficients. -/
theorem primitive_relation (hx : IsNormal X.S) (hw : Graphs.Regular W)
    (ht : IsNormal T.S) (hW : IsHProjective W.toSpec)
    (hq : QFactorial X) {S : Divisor T} {K : Divisor X} (ha : PushesTo a S K)
    (hb : PushesTo b S L) {E : Finset (Prime W)} (he : ExceptionalSet a b E)
    {Z : Variety k} {π : X.S ⟶ Z.S} (hz : IsIso Z.toSpec) {w : Divisor X →ₗ[ℝ] ℝ} (h : PrimitiveDegree π w)
    {f : Divisor W →ₗ[ℝ] Divisor T} (hf : ∀ M, PullsTo b M (f M)) :
    ∃ (A : Divisor W) (c : E → ℝ), IntegralDiv A ∧
      let M := L + w (-K) • A + ∑ i, c i • i.val.divisor
      AbsTrivial M ∧ ∀ Q : Prime T, ¬Exceptional a Q →
        ∃ z : ℤ, f M Q = S Q + w (-K) * z := by
  obtain ⟨D,hi,hd⟩ := h.2.1
  let q := w (-K)
  have hnum := (h.2.2.1 (K+q • D)).mp (by simp [q,hd])
  rw [NumEq,sub_zero] at hnum
  have htriv : AbsTrivial (K+q • D) :=
    ⟨hnum.1,fun C => hnum.2 C (fun _ _ => Z.toSpec.homeomorph.injective (Subsingleton.elim _ _))⟩
  obtain ⟨G,hG,_,hg⟩ := pullbackExists hx ht a _ hnum.1
  obtain ⟨N,hN,_⟩ := pushforwardUnique b hw.normal ht G
  obtain ⟨htN,hGN⟩ := push_trivial hw.normal ht hW (hw.realCartier N)
    (pull_trivial hx ht htriv hG) hN
  have hfg : f N = G := Finsupp.ext fun Q => (hf _ Q).unique (hGN Q) hw.normal
  obtain ⟨U,hU,hu⟩ := lift_integral hx ht a (realCartierOfFactorial hq D) hi
  obtain ⟨A,hA,_⟩ := pushforwardUnique b hw.normal ht U
  obtain ⟨c,hc⟩ := decompose (E := E) (L := N-(L+q • A)) (by
    intro P hp
    obtain ⟨Q,hQ,_⟩ := b.primeOver hw.normal P
    have hnot : ¬ Exceptional a Q := fun hh => hp ((he P Q hQ).mpr hh)
    let R : Prime X := ⟨_,not_not.mp hnot⟩
    rw [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,← hN P Q hQ,
      ← hb P Q hQ,← hA P Q hQ,hg R Q rfl,ha R Q rfl,hu R Q rfl]
    simp)
  refine ⟨A,c,integral_push hw.normal hA hU,?_⟩
  dsimp only
  rw [← hc,add_sub_cancel]
  refine ⟨htN,fun Q hQ => ?_⟩
  let R : Prime X := ⟨_,not_not.mp hQ⟩
  obtain ⟨z,hz⟩ := hi R
  exact ⟨z,by rw [hfg,hg R Q rfl,ha R Q rfl,Finsupp.add_apply,Finsupp.smul_apply,hz]; rfl⟩
end BCHM.Bounded.Index
end
