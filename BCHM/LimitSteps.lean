module

public import BCHM.Types.Nonvanishing
public import BCHM.NumericalDescent
public import BCHM.Session5.DesErrors
import BCHM.Session5.DesGraph
import BCHM.Session5.MovDegrees
import BCHM.Session5.DesFibreLimit
import BCHM.Session5.DesSpread
import BCHM.Session5.TrivialImage
import BCHM.Session5.SteinBase
import BCHM.Session5.DesAbsolute
import BCHM.Session5.DesRealOrder
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Filter
open scoped Topology
variable {k : Type u} [Field k] {X Y W U V Z : Variety k}

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

def Lost (φ : BirationalContraction π) : Set (Prime X) :=
  {P | ∃ E : Prime φ.W, φ.a.f E.val = P.val ∧ Exceptional φ.b E}

/-- The finite collection of increasing fixed traces, before taking the limit. -/
structure ErrorTraces {P : LimitProblem π ζ} (S : MovingSequence P) (a : Modification W X) where
  D : Divisor W
  H : Divisor W
  d : PullsTo a P.D D
  h : PullsTo a P.H H
  N : ℕ → Divisor W
  traced : ∀ i, MovingTrace S i a (D + S.t i • H - N i)
  eff : ∀ i, 0 ≤ N i
  mono : Monotone N
  finite : ∃ F : Finset (Prime W), ∀ i, (N i).support ⊆ F

-- @supports limit:bounded
-- @proof limit:coefficients | 11806 | standard
/-- An increasing sequence of effective divisors with finite common support
and bounded coefficients on the chosen primes has a coefficientwise limit
on those primes. The other coefficients may be set to zero. -/
theorem partialLimit (N : ℕ → Divisor W) (hm : Monotone N) (he : ∀ i, 0 ≤ N i)
    (hf : ∃ F : Finset (Prime W), ∀ i, (N i).support ⊆ F) (J : Set (Prime W))
    (hb : ∀ Q ∈ J, BddAbove (Set.range fun i => N i Q)) :
    ∃ L : Divisor W, 0 ≤ L ∧ (∀ Q ∉ J, L Q = 0) ∧
      ∀ Q ∈ J, Tendsto (fun i => N i Q) atTop (𝓝 (L Q)) := by
  obtain ⟨F, hF⟩ := hf
  let l := fun Q => if Q ∈ J then ⨆ i, N i Q else 0
  have hsupport (Q : Prime W) (hQ : l Q ≠ 0) : Q ∈ F := by
    by_contra h
    have hzero : ∀ i, N i Q = 0 := fun i =>
      Finsupp.notMem_support_iff.mp fun hm => h (hF i hm)
    exact hQ (by simp [l, hzero])
  refine ⟨Finsupp.onFinset F l hsupport, ?_, ?_, ?_⟩
  · intro Q
    change (0 : ℝ) ≤ l Q
    by_cases h : Q ∈ J
    · simpa only [l, ite_eq_left h] using
        (show (0 : ℝ) ≤ N 0 Q from he 0 Q).trans (le_ciSup (hb Q h) 0)
    · simp [l, h]
  · intro Q h
    exact ite_eq_right h
  · intro Q h
    rw [Finsupp.onFinset_apply, show l Q = ⨆ i, N i Q from ite_eq_left h]
    exact tendsto_atTop_ciSup (fun i j hij => hm hij Q) (hb Q h)

variable [alg : IsAlgClosed k]
include alg

-- @supports limit:tail limit:traces
-- @proof limit:nested | 10766 | hard
/-- Along a decreasing sequence of strict perturbation models the sets of
contracted source primes are nested and bounded by the relative Picard number. -/
theorem nestedPrimes (P : LimitProblem π ζ) (S : MovingSequence P)
    (c : CartierCoordinates π) :
    Monotone (fun i => Lost (S.T i).φ) ∧
      ∀ i, (Lost (S.T i).φ).Finite ∧ (Lost (S.T i).φ).ncard ≤ c.rank := by
  refine ⟨?_, fun i => lostBound (S.T i).φ P.normal P.qfact c _ (fun _ h => h)⟩
  intro i j hij
  obtain rfl | hlt := hij.eq_or_lt
  · exact le_rfl
  obtain ⟨A, ha, hA⟩ := traceBase S i
  obtain ⟨B, hb, hB⟩ := traceBase S j
  have hh := pullsIdentity P.normal (realCartierOfFactorial P.qfact P.H)
  have hle := orderedErrors S i j hlt (Modification.identity X) P.normal (D := P.D) hh ha hb
  exact fun Q hQ => (hB Q).mp (lt_of_lt_of_le ((hA Q).mpr hQ) (hle Q))

lemma maximalLost (P : LimitProblem π ζ) (S : MovingSequence P) :
    ∃ m : ℕ, (Lost (S.T m).φ).Finite ∧ (∀ i, Lost (S.T i).φ ⊆ Lost (S.T m).φ) ∧
      ∀ i ≥ m, Lost (S.T i).φ = Lost (S.T m).φ := by
  have hπ : ProjectiveOver π := by
    rw [← P.comp]
    exact ⟨IsProjectiveMorphism.comp P.contraction.1.1 P.base.1,
      by rw [Category.assoc, P.base.2, P.contraction.1.2]⟩
  obtain ⟨c⟩ := numericalLattice π hπ P.normal
  obtain ⟨hmono, hcard⟩ := nestedPrimes P S c
  let f := fun i => (Lost (S.T i).φ).ncard
  have hb : BddAbove (Set.range f) := ⟨c.rank, by rintro _ ⟨i, rfl⟩; exact (hcard i).2⟩
  obtain ⟨m, hm⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  have ht (i : ℕ) (hi : m ≤ i) : Lost (S.T i).φ = Lost (S.T m).φ := by
    refine (Set.eq_of_subset_of_ncard_le (hmono hi) ?_ (hcard i).1).symm
    exact (show f i ≤ _ from le_csSup hb (Set.mem_range_self i)).trans_eq hm.symm
  refine ⟨m, (hcard m).1, ?_, ht⟩
  intro i
  rcases le_total i m with h | h
  · exact hmono h
  · exact (ht i h).le

omit alg in
private lemma retainedOnGraph (φ : BirationalContraction π) (hx : IsNormal X.S)
    (u : Modification W φ.W) (E : Prime W) (P : Prime X)
    (he : φ.a.f (u.f E.val) = P.val) :
    Order.coheight (φ.b.f (u.f E.val)) = 1 ↔ P ∉ Lost φ := by
  let F : Prime φ.W := ⟨u.f E.val, Resolution.coheight_one φ.a hx _ (by rw [he, P.property])⟩
  exact not_not.symm.trans
    (strictPrime (φ := φ) hx F P he).not.symm

omit alg in
private lemma retainedOverSource (φ : BirationalContraction π)
    (u : Modification W φ.W) (E : Prime W) (h : Order.coheight (φ.b.f (u.f E.val)) = 1) :
    Order.coheight (φ.a.f (u.f E.val)) = 1 :=
  φ.noExtraction ⟨u.f E.val, Resolution.coheight_one φ.b φ.normal _ h⟩ h

-- @supports nv:drop
-- @proof limit:tail | 12066 | hard
/-- Past one index every comparison between perturbation models is a small
marked map, and both the unperturbed class and the scaling divisor transform. -/
theorem smallComparisons (P : LimitProblem π ζ) (S : MovingSequence P) :
    ∀ᶠ i in atTop, ∀ j ≥ i, ∃ φ : BirationalContraction (S.T i).φ.ρ,
      SmallMap φ ∧ ∃ e : φ.Y.S ≅ (S.T j).φ.Y.S, e.hom ≫ (S.T j).φ.ρ = φ.ρ ∧
        ∃ D H, TransformsTo φ (S.T i).D D ∧ TransformsTo φ (S.T i).H H ∧
          ProperRestriction e.hom (S.T j).D D ∧ ProperRestriction e.hom (S.T j).H H := by
  obtain ⟨m, _, _, hm⟩ := maximalLost P S
  refine (eventually_ge_atTop m).mono fun i hi j hij => ?_
  let A := (S.T i).φ
  let B := (S.T j).φ
  have heq : Lost A = Lost B := (hm i hi).trans (hm j (hi.trans hij)).symm
  obtain ⟨R, u, v, hr, h⟩ := commonModel P.normal A.a B.a
  let a := chainMod u A.b
  let b := chainMod v B.b
  have hpoint (E : Prime R) : A.a.f (u.f E.val) = B.a.f (v.f E.val) :=
    congrArg (fun f : R.S ⟶ X.S => f E.val) h
  have hsmall (E : Prime R) : Order.coheight (a.f E.val) = 1 ↔ Order.coheight (b.f E.val) = 1 := by
    by_cases hc : Order.coheight (A.a.f (u.f E.val)) = 1
    · let Q : Prime X := ⟨_, hc⟩
      exact (retainedOnGraph A P.normal u E Q rfl).trans
        ((show Q ∉ Lost A ↔ Q ∉ Lost B by rw [heq]).trans
          (retainedOnGraph B P.normal v E Q (hpoint E).symm).symm)
    · exact iff_of_false (fun he => hc (retainedOverSource A u E he))
        (fun he => hc (by rw [hpoint E]; exact retainedOverSource B v E he))
  have hover : a.f ≫ A.ρ = b.f ≫ B.ρ := by
    change (u.f ≫ A.b.f) ≫ A.ρ = (v.f ≫ B.b.f) ≫ B.ρ
    rw [Category.assoc, Category.assoc, ← A.overBase, ← B.overBase,
      ← Category.assoc, h, Category.assoc]
  let φ : BirationalContraction A.ρ :=
    ⟨B.Y, B.normal, B.ρ, B.projective, R, hr, a, b, hover, fun E => (hsmall E).mpr⟩
  have htrans {J : Divisor X} {D : Divisor A.Y} {G : Divisor B.Y}
      (hD : TransformsTo A J D) (hG : TransformsTo B J G) : TransformsTo φ D G := by
    intro E Q F hQ hF
    have h₁ : Order.coheight (A.b.f (u.f E.val)) = 1 :=
      (congrArg Order.coheight hQ).trans Q.property
    have h₂ : Order.coheight (B.b.f (v.f E.val)) = 1 := (hsmall E).mp h₁
    let T : Prime X := ⟨_, retainedOverSource A u E h₁⟩
    let L : Prime A.W := ⟨_, Resolution.coheight_one A.b A.normal _ h₁⟩
    let M : Prime B.W := ⟨_, Resolution.coheight_one B.b B.normal _ h₂⟩
    exact (hG M T F (hpoint E).symm hF).trans (hD L T Q rfl hQ).symm
  have hid (D : Divisor B.Y) : ProperRestriction (𝟙 B.Y.S) D D := by
    have hd := realCartierOfFactorial (S.T j).model.1 D
    exact pullProper (Modification.identity B.Y) B.normal B.normal hd (pullsIdentity B.normal hd)
  exact ⟨φ, fun E => (hsmall E).mp, Iso.refl _, Category.id_comp _, (S.T j).D, (S.T j).H,
    htrans (S.T i).td (S.T j).td, htrans (S.T i).th (S.T j).th, hid _, hid _⟩

-- @supports nv:traces
-- @proof limit:traces | 11791 | hard
/-- On any fixed regular model the differences from the traces are effective,
increasing and supported on the exceptional primes and the finite list of
lost primes. -/
theorem fixedTraces (P : LimitProblem π ζ) (S : MovingSequence P)
    (a : Modification W X) (hw : Regular W) : Nonempty (ErrorTraces S a) := by
  have hn := normalOfRegular hw
  obtain ⟨D, hd, _, hp⟩ := pullbackExists P.normal hn a P.D (realCartierOfFactorial P.qfact _)
  obtain ⟨H, hh, _, hq⟩ := pullbackExists P.normal hn a P.H (realCartierOfFactorial P.qfact _)
  choose A ha hle using fun i => effectiveTrace S i a hn hd hh
  let N := fun i => D + S.t i • H - A i
  have hpos (i : ℕ) : 0 ≤ N i := sub_nonneg.mpr (hle i)
  refine ⟨⟨D, H, hd, hh, N, ?_, hpos, ?_, ?_⟩⟩
  · intro i
    unfold N
    rw [sub_sub_cancel]
    exact ha i
  · intro i j hij
    obtain rfl | hlt := hij.eq_or_lt
    · exact le_rfl
    exact orderedErrors S i j hlt a hn hh (ha i) (ha j)
  obtain ⟨m, hm, hmax, _⟩ := maximalLost P S
  choose E he using fun Q => liftPrime a P.normal Q
  refine ⟨((finiteExceptional a).union (hm.image E)).toFinset, ?_⟩
  intro i F hF
  rw [Set.Finite.mem_toFinset]
  by_cases h : Exceptional a F
  · exact .inl h
  let Q : Prime X := ⟨a.f F.val, not_not.mp h⟩
  refine Or.inr ⟨Q, hmax i ?_, (a.primeOver P.normal Q).unique (he Q) rfl⟩
  obtain ⟨B, hb, hB⟩ := traceBase S i
  have ht := movingTracePush (Modification.identity X) a a P.normal hn
    (Category.comp_id _) hb (ha i) Q F rfl
  apply (hB Q).mp
  have hgt : 0 < N i F := lt_of_le_of_ne (hpos i F) (Finsupp.mem_support_iff.mp hF).symm
  simpa only [N, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
    hp Q F rfl, hq Q F rfl, ht] using hgt

-- @supports nv:traces
-- @proof limit:bounded | 11809 | hard
/-- Intersecting the movable traces on the generic fibre with a fixed ample
power bounds each horizontal error coefficient independently of the index.
Thus the horizontal part of the error has a finite limit. -/
theorem boundedHorizontal (hπ : Function.Surjective π) (P : LimitProblem π ζ)
    (S : MovingSequence P) (a : Modification W X) (hw : Regular W) (T : ErrorTraces S a) :
    (∀ Q : Prime W, π (a.f Q.val) = genericPoint U.S →
      BddAbove (Set.range fun i => T.N i Q)) ∧ Nonempty (LimitingPart S a) := by
  have hn := normalOfRegular hw
  have hproject : ProjectiveOver (a.f ≫ π) := by
    rw [← P.comp]
    exact ⟨IsProjectiveMorphism.comp a.projective.1
      (IsProjectiveMorphism.comp P.contraction.1.1 P.base.1),
      by rw [Category.assoc,Category.assoc,P.base.2,P.contraction.1.2,a.projective.2]⟩
  let J : Set (Prime W) := {Q | π (a.f Q.val) = genericPoint U.S}
  have hb (Q : Prime W) (hq : Q ∈ J) : BddAbove (Set.range fun i => T.N i Q) := by
    obtain ⟨O,hO,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (π (a.f Q.val)))
    let V : U.S.affineOpens := ⟨O,hO⟩
    let D := (T.D ⊔ 0) + S.t 0 • (T.H ⊔ 0)
    obtain ⟨G,A,hg,ha,hDA⟩ := generatedDominates hproject hw D V Q.val hv
    obtain ⟨C,hC⟩ := horizontalRealOrder hproject hn Q hq V hv hg
    refine ⟨G Q + C,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨B,hb,hAB⟩ := lowerMovingTrace a hn V Q.val hv (T.traced i)
    have hle (F : Prime W) (hf : π (a.f F.val) ∈ O) : T.N i F ≤ G F + (A + B) F := by
      have h₁ : T.D F ≤ (T.D ⊔ 0) F := (le_sup_left : T.D ≤ T.D ⊔ 0) F
      have h₂ : T.H F ≤ (T.H ⊔ 0) F := (le_sup_left : T.H ≤ T.H ⊔ 0) F
      have h₃ : 0 ≤ (T.H ⊔ 0) F := (le_sup_right : 0 ≤ T.H ⊔ 0) F
      have h₄ := mul_le_mul_of_nonneg_left h₂ (S.T i).pos.le
      have h₅ := mul_le_mul_of_nonneg_right (S.decreasing.antitone (Nat.zero_le i)) h₃
      have h₆ := hAB F hf
      have h₇ := hDA F hf
      simp only [D,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at h₆ h₇ ⊢
      linarith
    exact (hle Q hv).trans (add_le_add_right
      (hC _ (principalAdd ha hb) (fun F hf => (T.eff i F).trans (hle F hf))) _)
  obtain ⟨L,hL,_,hl⟩ := partialLimit T.N T.mono T.eff T.finite J hb
  exact ⟨hb,⟨⟨T.D,T.H,T.d,T.h,T.N,T.traced,T.eff,T.mono,T.finite,L,hL,hl⟩⟩⟩

-- @supports limit:fibre
-- @proof limit:index | 11828 | hard
/-- A pseudo-effective class on a normal projective variety with zero mixed
degree against an ample power is numerically trivial. -/
theorem zeroMixedEffective (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {n : ℕ} (I : IntersectionForm X (n+1)) (D H : Divisor X)
    (hh : AbsAmple H) (hc : RCartier D)
    (hd : ∀ ε : ℝ, 0 < ε → AbsBig (D+ε • H))
    (he : I.value (Fin.cons D (fun _ => H)) = 0) : AbsTrivial D := by
  cases n with
  | zero =>
    have h : topologicalKrullDim X.S = 1 := by simpa using I.dimension
    exact nefMixedZero hx hp I H D hh (Increment.curveNef hx hc hh hd h) he
  | succ n => exact Increment.zeroIndex hx hp I hc hh hd he

variable [unc : Uncountable k]
include unc

-- @supports nv:traces nv:eq:desc
-- @proof limit:fibre | 11820 | research
/-- On a regular resolving model the limit trace has degree zero on every
curve over a very general quotient point. Only horizontal coefficients
enter the test, so it is independent of all vertical choices. -/
theorem zeroOnGeneralFibre (hπ : Function.Surjective π) (P : LimitProblem π ζ)
    (S : MovingSequence P) (Q : MapGraph π) (hq : NullQuotient S.total Q)
    (a : Modification W X) (g : W.S ⟶ Q.Y.S) (hw : Regular W) (hg : Resolves Q a g)
    (L : LimitingPart S a) :
    VeryGeneral Q.Y fun y => ∀ C : Curve W, C.Vertical g →
      g (C.f (genericPoint C.T.S)) = y → ZeroOn (L.D - L.limit) C := by
  have hn := normalOfRegular hw
  have he := GeneralFibre.resolvesOver Q a g hg
  have := Q.projective.1.isSeparated
  have hp : ProjectiveOver g :=
    ⟨IsProjectiveMorphism.of_comp g Q.ρ (by
      rw [he]
      exact IsProjectiveMorphism.comp a.projective.1 P.projective.1),
      by rw [← Q.projective.2,← Category.assoc,he,Category.assoc,P.projective.2,a.projective.2]⟩
  obtain ⟨J,hJ⟩ := L.finite
  let s := L.D.support ∪ L.H.support ∪ J ∪ L.limit.support
  have h₁ := hq.2.2.1 W a g hn hg
  have h₂ := GeneralFibre.mixedAll S Q a g hw hp he L
  have h₃ := GeneralFibre.omitVertical hπ Q a g he hw s
  refine ((h₁.inter h₂).inter h₃).imp ?_
  rintro y ⟨⟨⟨F,hF⟩,hm⟩,hu⟩
  let e := F.a.f ≫ F.i
  have hk : e ≫ W.toSpec = F.F.toSpec := by
    unfold e
    rw [Category.assoc,F.overK,F.a.projective.2]
  obtain ⟨R,hR⟩ := hu F
  have hR' (P : Prime W) : RCartier (R P) := Session1.realCartier (hR P).1.2.1
  let D (i : ℕ) := L.D + S.t i • L.H - L.N i
  let B := L.D - L.limit
  let c (A : Divisor W) (T : Prime W) :=
    if π (a.f T.val) = genericPoint U.S then A T else (0 : ℝ)
  have res (A : Divisor W) (hA : A.support ⊆ s) :
      Restricts e A (∑ T ∈ s,c A T • R T) := by
    refine GeneralFibre.finiteRestriction R (fun T => (hR T).1) _ _ hA (c A) ?_
    intro T ht
    unfold c
    split
    · exact Or.inl rfl
    · exact Or.inr ((hR T).2 ht ‹_›)
  have hB : B.support ⊆ s := by
    intro T ht
    by_contra h
    simp only [s,Finset.mem_union,not_or] at h
    exact Finsupp.mem_support_iff.mp ht (by
      simp [B,Finsupp.notMem_support_iff.mp h.1.1.1,Finsupp.notMem_support_iff.mp h.2])
  have hD (i) : (D i).support ⊆ s := by
    intro T ht
    by_contra h
    simp only [s,Finset.mem_union,not_or] at h
    have hn : T ∉ (L.N i).support := fun hT => h.1.2 (hJ i hT)
    exact Finsupp.mem_support_iff.mp ht (by
      simp [D,Finsupp.notMem_support_iff.mp h.1.1.1,Finsupp.notMem_support_iff.mp h.1.1.2,
        Finsupp.notMem_support_iff.mp hn])
  have hc (T : Prime W) : Tendsto (fun i => c (D i) T) atTop (𝓝 (c B T)) := by
    by_cases h : π (a.f T.val) = genericPoint U.S
    · simpa [c,h,D,B] using ((tendsto_const_nhds (x := L.D T)).add
        (S.tends.mul_const (L.H T))).sub (L.convergence T h)
    simp only [c,h,if_false]
    exact tendsto_const_nhds
  obtain ⟨H,ha,_⟩ := Session1.effectiveAmple F.normal (overSpec F.F F.proper)
  have hh : AbsAmple H :=
    ⟨specBase k,F.F.toSpec,inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),
      overSpec F.F F.proper,Session1.ampleOfCartier ha⟩
  obtain ⟨d,hd,hf⟩ := hF H hh
  have dim : ∃ n : ℕ, topologicalKrullDim F.F.S = (n+1 : ℕ) := by
    obtain ⟨T,u,_,_,_,n,I,_⟩ := hf 0
    exact ⟨n,(modelDimension u).symm.trans I.dimension⟩
  obtain ⟨n,hn'⟩ := dim
  obtain ⟨I⟩ := intersectionExists F.normal F.proper _ hn'
  choose E hE hpos hq' using fun i => hm i F I H hh ha.1 (d i) (by
    rw [Category.assoc]
    exact hf i)
  have hdeg (i : ℕ) := GeneralFibre.sourceDegree F.normal hn hk (res _ (hD i)) (hE i)
  obtain ⟨hbig,hq₀⟩ := GeneralFibre.liftLimit F.normal F.proper I hh ha.1 R hR' s
    (fun i => c (D i)) (c B) hc E (fun i => GeneralFibre.tgt (hE i)) hpos hdeg d hd hq'
  have ht := zeroMixedEffective F.normal F.proper I _ _ hh (GeneralFibre.tgt (res B hB)) hbig hq₀
  intro C hv hC
  have hsub : Set.range C.f ⊆ Set.range e := by
    rw [show Set.range e = g ⁻¹' {y} from NR.normalizedFibreRange F]
    rintro _ ⟨x,rfl⟩
    exact (hv x (genericPoint C.T.S)).trans hC
  have hcB := GeneralFibre.src (res B hB)
  have h₀ := NR.trivialOnImage hn F.normal F.proper hk hcB (res B hB) ht C hsub
  obtain ⟨G,hG⟩ := (degreeRestriction C B hcB hn).1
  refine ⟨G,hG,?_⟩
  rw [(degreeRestriction C B hcB hn).2 G hG] at h₀
  simpa [fieldDegreeOne C] using h₀

-- @supports nv:eq:desc
-- @proof limit:pull | 11816 | hard
/-- Under a further regular modification the limiting horizontal error
pushes forward compatibly. This only compares primes dominating the base. -/
theorem compatibleTrace (P : LimitProblem π ζ) (S : MovingSequence P)
    (a : Modification W X) (b : Modification Y W) (c : Modification Y X)
    (hw : Regular W) (hy : Regular Y) (h : b.f ≫ a.f = c.f)
    (L : LimitingPart S a) (M : LimitingPart S c)
    (Q : Prime W) (E : Prime Y) (hq : b.f E.val = Q.val)
    (hh : π (a.f Q.val) = genericPoint U.S) : M.limit E = L.limit Q := by
  have hW := normalOfRegular hw
  have hY := normalOfRegular hy
  have hD := equalImages P.normal hW hY h (realCartierOfFactorial P.qfact P.D) L.d M.d Q E hq
  have hH := equalImages P.normal hW hY h (realCartierOfFactorial P.qfact P.H) L.h M.h Q E hq
  have he (i : ℕ) : M.N i E = L.N i Q := by
    have ht := movingTracePush a b c hW hY h (L.traced i) (M.traced i) Q E hq
    simpa only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, hD, hH,
      sub_right_inj] using ht
  have hv := M.convergence E (by rw [← h, Scheme.Hom.comp_apply, hq, hh])
  simp_rw [he] at hv
  exact tendsto_nhds_unique hv (L.convergence Q hh)

-- @supports nv:eq:desc nv:spread
-- @proof limit:spread | 12147 | hard
/-- For a fixed real Cartier class with geometrically irreducible general
fibres, the two vanishing intersection tests on very general fibres suffice
for numerical triviality over a dense open. -/
theorem spreadIndexTests (hπ : ProjectiveOver π) (hs : Function.Surjective π)
    (hx : IsNormal X.S) (D H : Divisor X) (hd : RCartier D) (ha : Ample π H)
    (h : VeryGeneral U fun u => ∃ (F : NormalizedFibre π u) (A B : Divisor F.F),
      Restricts (F.a.f ≫ F.i) H A ∧ Restricts (F.a.f ≫ F.i) D B ∧
      (∀ (n : ℕ) (I : IntersectionForm F.F (n+1)), I.value (Fin.cons B (fun _ => A)) = 0) ∧
      (∀ (n : ℕ) (I : IntersectionForm F.F (n+2)), I.pair A B B = 0)) :
    TrivialOnOpen π D := by
  apply Complete.trivial hπ hx hd
  refine Complete.reduction hπ hs hx D hd ?_ Complete.projectiveCase
  apply h.imp
  rintro u ⟨F,A,B,hA,hB,h₁,h₂⟩
  refine ⟨?_,Complete.onNormalized hx hd ha F hA hB h₁ h₂⟩
  rw [← F.image,← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ F.i.continuous.continuousOn

-- @supports nv:eq:desc
-- @proof limit:resolve | 11844 | hard
/-- Resolve the quotient base and its rational map to get a contraction of
regular models. The dimension of the generic fibre stays positive. -/
theorem resolveQuotient {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (P : LimitProblem π ζ) (S : MovingSequence P) (Q : MapGraph π)
    (hq : NullQuotient S.total Q) :
    ∃ (Y V : Variety k) (a : Modification Y X) (b : Modification V Q.Y) (g : Y.S ⟶ V.S),
      Regular Y ∧ Regular V ∧ Contraction g ∧ Resolves Q a (g ≫ b.f) ∧
        topologicalKrullDim V.S < topologicalKrullDim Y.S := by
  have : Fact p.Prime := ⟨hp⟩
  have hF : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ fun x => IsAlgClosed.exists_pow_nat_eq x hp.pos
  obtain ⟨V, b, _, hv, _⟩ := initialResolution hF Q.normalY
  obtain ⟨Y, c, g, hy, hg, he⟩ :=
    regularOverModified hF Q.b Q.normal hq.1 b (normalOfRegular hv)
  let a := chainMod c Q.a
  refine ⟨Y, V, a, b, g, hy, hv, hg,
    ⟨Y, Modification.identity Y, c, Category.id_comp _, (Category.id_comp _).trans he⟩, ?_⟩
  rw [modelDimension b, modelDimension a]
  exact hq.2.1

end BCHM.NV
end
end

