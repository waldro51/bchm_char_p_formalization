module

public import BCHM.Types.Nonvanishing
public import BCHM.Session5.Rational
public import BCHM.Session5.Reserve
public import BCHM.Session5.Raise
public import BCHM.Session5.DescendTwists
public import BCHM.Session5.BigBase
public import BCHM.Session5.SteinBase
public import BCHM.Session5.MovCovers
public import BCHM.Session5.PseudoDescent
public import BCHM.Session5.FieldLift
public import BCHM.Foundations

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

-- The proof of chooseSequence lives in Session5.Sequence. It uses
-- effectiveModel, whose proof imports the pushNumerical lemma below.

-- The finite quotient case is proved in Session5.FiniteBase,
-- after the limiting traces and the effective case are available.

-- Late numerical triviality is proved in Session5.Late using
-- the fibre estimates and numerical spreading in Session5.Traces.

/-- Keep the morphism to the original graph so that the numerical
comparison there can be applied to every subsequent model. -/
theorem raisedOnGraph [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (K B : Divisor X)
    (hk : KltPair K B) (hb : Big π B) (Q : MapGraph π) :
    ∃ (T : Variety k) (a : Modification T X) (b : Modification T Q.W)
      (L Λ D F : Divisor T), b.f ≫ Q.a.f = a.f ∧ Regular T ∧ KltPair L Λ ∧
      Big (a.f ≫ π) Λ ∧ PullsTo a (K+B) D ∧ L+Λ = D+F ∧ 0 ≤ F ∧
      (∀ E ∈ F.support, Exceptional a E) := by
  obtain ⟨T,a,b,_,S,heq,_,ht,hS,hbad,hstrict⟩ := resolveTwoGraphs hp hk.1.1 B Q Q
  obtain ⟨L,Λ,D,F,hk',hbig,hpull,he,hF,hF',_⟩ :=
    raiseOnModel hπ hx hk hb a ht S hS hbad hstrict
  exact ⟨T,a,b,L,Λ,D,F,heq,fun t => (hstrict t).1,hk',hbig,hpull,he,hF,hF'⟩

-- @supports nv:drop
-- @proof drop:boundary | 12080 | hard
/-- On a resolution of the rational map raise each exceptional coefficient
above its crepant value while keeping a big klt boundary. -/
theorem raisedBoundary [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (K B : Divisor X)
    (hk : KltPair K B) (hb : Big π B) (Q : MapGraph π) :
    ∃ (T : Variety k) (a : Modification T X) (g : T.S ⟶ Q.Y.S)
      (L Λ D F : Divisor T), Resolves Q a g ∧ Regular T ∧ KltPair L Λ ∧
      Big (a.f ≫ π) Λ ∧ PullsTo a (K+B) D ∧ L+Λ = D+F ∧ 0 ≤ F ∧
      (∀ E ∈ F.support, Exceptional a E) := by
  obtain ⟨T,a,b,L,Λ,D,F,hc,h⟩ := raisedOnGraph hp hπ hx K B hk hb Q
  exact ⟨T,a,b.f ≫ Q.b,L,Λ,D,F,resolvesOfLift Q a b.f hc,h⟩

-- @supports nv:drop
-- @proof drop:vertical | 12099 | hard
/-- If the representative is effective above a dense open, finitely many
pullbacks of base divisors suffice to cover the remaining negative primes. -/
theorem coverVertical (hπ : ProjectiveOver π) (hs : Function.Surjective π)
    (hx : IsNormal X.S) (D : Divisor X) (O : U.S.Opens) (ho : O ≠ ⊥)
    (h : ∀ E : Prime X, π E.val ∈ O → 0 ≤ D E) : EffectiveOver π D := by
  obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp
    (show (O : Set U.S) ≠ ∅ from fun e => ho (Opens.ext e))
  obtain ⟨x, rfl⟩ := hs u
  have hg : π (genericPoint X.S) ∈ O :=
    ((genericPoint_spec X.S).mem_open_set_iff (π ⁻¹ᵁ O).isOpen).mpr ⟨x, trivial, hu⟩
  exact Session5.clearVertical hx O hg h

-- @supports nv:drop
-- @proof drop:stein | 12108 | hard
/-- If a semiample contraction is trivial on the general fibre of a Stein
map, its intermediate base is birational to the original base. -/
theorem birationalBase [IsAlgClosed k] (hx : IsNormal X.S)
    (hπ : Contraction π) (g : X.S ⟶ Z.S) (hg : Contraction g)
    (hζ : ProjectiveOver ζ) (hc : g ≫ ζ = π) (A : Divisor Z) (D : Divisor X)
    (ha : Ample ζ A) (hd : Restricts g A D) (ht : TrivialOnOpen π D) :
    ∃ b : Modification Z U, b.f = ζ := by
  obtain ⟨O,ho,ht⟩ := ht
  have := NR.varietyFiniteType U
  have := LocallyOfFiniteType.jacobsonSpace U.toSpec
  obtain ⟨x,hxO,hxc⟩ := nonempty_inter_closedPoints
    (Set.ne_empty_iff_nonempty.mp (show (O : Set U.S) ≠ ∅ from fun h => ho (Opens.ext h)))
    O.isOpen.isLocallyClosed
  apply birationalOfFiniteFibre hπ g hg hζ hc x
  apply finiteFibreNoCurve hζ x hxc
  intro C hC
  have hv : C.Vertical ζ := fun t u => (hC t).trans (hC u).symm
  obtain ⟨B,l,hl,hs,he,hv'⟩ := Foundations.liftCurve ζ g hg.1 hg.2.2.1 C hv
  have hu : π (B.f (genericPoint B.T.S)) = x := by
    rw [← hc]
    change ζ ((B.f ≫ g) _) = x
    rw [← he]
    exact hC _
  rw [hc] at hv'
  have hz := zeroOnDegree hx B (ht B hv' (hu.symm ▸ hxO))
  obtain ⟨d,e,hpos,he',hdeg⟩ := coverDegree l hs
  have hk : l ≫ C.T.toSpec = B.T.toSpec := by
    rw [← C.overK,← Category.assoc,he,Category.assoc,hg.1.2,B.overK]
  change mapDeg B B.f D = 0 at hz
  rw [mapDegRestriction hx hx hg.2.1 B B.overK hg.1.2 hd,← he,
    mapDegCover hx hg.2.1 hg.2.1 B C C.overK hk hs d e he' hdeg (Session1.ampleReal ha)] at hz
  exact (mul_pos (Nat.cast_pos.mpr hpos) (amplePositiveDegree hg.2.1 C ha hv)).ne' hz

private theorem pushLeOfTrivial [IsAlgClosed k] (a : Modification W X)
    (hx : IsNormal X.S) (hw : IsNormal W.S) {M N : Divisor W} {R : Divisor X}
    (hm : RCartier M) (hn : RCartier N)
    (hm0 : ∀ C : Curve W, C.Vertical a.f → degree C M = 0)
    (hn0 : ∀ C : Curve W, C.Vertical a.f → degree C N = 0)
    (hp : PushesTo a M R) (hq : PushesTo a N R) : N ≤ M := by
  apply sub_nonneg.mp
  refine negativity a hx hw (M-N) 0 ?_ ?_ le_rfl
  · rw [neg_sub]
    apply (nefCurveCriterion _ a.projective hw _ (Session1.realSub hn hm)).mpr
    intro C hC
    have he := linearDegree hw C N M (-1) hn hm
    rw [hn0 C hC, hm0 C hC, neg_one_smul, ← sub_eq_add_neg, mul_zero, add_zero] at he
    exact he.ge
  · intro P Q hQ
    rw [Finsupp.sub_apply, hp P Q hQ, hq P Q hQ, sub_self, Finsupp.zero_apply]

-- @supports drop:pseudo
-- @proof drop:push | 12118 | hard
/-- Numerical equivalence is preserved by birational pushforward to a
normal rationally factorial target, by negativity in both directions. -/
theorem pushNumerical [IsAlgClosed k] (a : Modification W X) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hf : QFactorial X)
    (D E : Divisor W) (D' E' : Divisor X) (hd : PushesTo a D D') (he : PushesTo a E E')
    (h : NumEq (a.f ≫ π) D E) : NumEq π D' E' := by
  have hr := realCartierOfFactorial hf (D'-E')
  obtain ⟨L, hl, hc, hs⟩ := pullbackExists hx hw a _ hr
  have hz (C : Curve W) (hv : C.Vertical a.f) : degree C L = 0 := by
    have ht := pullRestricts hx hw hl C.f
      (restrictsConstant (g := C.f ≫ a.f) hv hr)
    simpa using (degreeRestriction C L hc hw).2 _ ht
  have h0 (C : Curve W) (hv : C.Vertical a.f) : degree C (D-E) = 0 := by
    exact h.2 C (fun x y => congrArg π (hv x y))
  have hp : PushesTo a (D-E) (D'-E') := by
    intro P Q hq
    rw [Finsupp.sub_apply, Finsupp.sub_apply, hd P Q hq, he P Q hq]
  have heq : D-E = L := le_antisymm
    (pushLeOfTrivial a hx hw hc h.1 hz h0 hs hp)
    (pushLeOfTrivial a hx hw h.1 hc h0 hz hp hs)
  rw [← heq] at hl
  refine ⟨hr, fun C hv => ?_⟩
  obtain ⟨A, g, hg, hsur, he, hA⟩ :=
    Foundations.liftCurve π a.f a.projective (Resolution.surjective a) C hv
  obtain ⟨d, e, hd, he', hdeg⟩ := coverDegree g hsur
  have hk : g ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK, ← Category.assoc, he, Category.assoc, a.projective.2, A.overK]
  have ht := h.2 A hA
  change mapDeg A A.f (D-E) = 0 at ht
  rw [mapDegPull hw hw hx A A.overK hr hl, ← he,
    mapDegCover hw hx hx A C C.overK hk hsur d e he' hdeg hr] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

-- @supports nv:drop
-- @proof drop:pseudo | 12124 | research
/-- Descend pseudo-effectivity through a contraction by a uniform bound
for the twists needed to expand sections of ample perturbations. -/
theorem descendPseudo [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hx : IsNormal X.S) (g : X.S ⟶ Z.S) (hg : Contraction g) (hζ : ProjectiveOver ζ)
    (M : Divisor Z) (D : Divisor X) (h : Restricts g M D) (hd : PseudoEffective (g ≫ ζ) D) :
    PseudoEffective ζ M := by
  exact pseudoDescends hx hg hζ h hd

-- @supports nv:theorem
-- @proof drop:return | 12138 | hard
/-- Pull the smaller problem's effective representative up to the common
model, add the effective difference and discard old exceptional terms. -/
theorem returnEffective {ρ : Y.S ⟶ U.S} (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (a : Modification W X) (b : Modification W Y)
    (hw : IsNormal W.S) (hc : a.f ≫ π = b.f ≫ ρ) (M : Divisor X) (N : Divisor Y)
    (D D' E F : Divisor W) (hd : PullsTo a M D) (hn : PullsTo b N D')
    (he : 0 ≤ E) (hf : 0 ≤ F) (hex : ∀ G ∈ F.support, Exceptional a G)
    (h : RelLinEq (a.f ≫ π) (D + F) (D' + E)) (h' : EffectiveOver ρ N) :
    EffectiveOver π M := by
  obtain ⟨H, hh, hl⟩ := h'
  obtain ⟨J, hj, hr⟩ := Session5.upEffective hy hw hn hh hl
  rw [← hc] at hr
  have heq := h.trans (hr.add (RelLinEq.refl _ E))
  obtain ⟨T, ht, hp⟩ := Session5.downDifference a hx hw (π := π) heq
  refine ⟨M-T, ?_, ht.congrDiff (by rw [sub_sub_cancel, sub_zero])⟩
  intro P
  obtain ⟨Q, hQ, _⟩ := a.primeOver hx P
  have hz : F Q = 0 := Finsupp.notMem_support_iff.mp fun hm =>
    hex Q hm (by rw [hQ, P.property])
  rw [Finsupp.zero_apply, Finsupp.sub_apply, ← hp P Q hQ, ← hd.pushesTo hx hw P Q hQ,
    Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, hz, add_zero, sub_sub_cancel]
  exact add_nonneg (hj Q) (he Q)

-- @supports drop:induction
-- @proof drop:big | 11744 | standard
/-- A big base class gives an effective representative before taking
any limit or changing the model. -/
theorem bigBase (P : LimitProblem π ζ) (hb : Big ζ P.M) :
    EffectiveOver π (P.K+P.B) := by
  have hz := P.contraction.2.1
  have he := effectiveRestriction P.contraction.2.2.1 hz P.pull
    (show EffectiveOver ζ P.M from Session5.bigEffective hz hb)
  rw [P.comp] at he
  obtain ⟨E, he, hE⟩ := he
  exact ⟨E, he, P.adjoint.trans hE⟩

-- @supports nv:theorem
-- @proof drop:identity | 11742 | hard
/-- On a variety projective over the ground field, Kodaira perturbation
with a reserved very ample summand gives the initial identity limit problem. -/
theorem identityProblem [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (K B : Divisor X)
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (hproj : IsHProjective X.toSpec) :
    ∃ P : LimitProblem π π, P.f = 𝟙 X.S ∧ RelLinEq π (P.K+P.B) (K+B) :=
  (identityProblemIff hp hr hπ hx K B hk hb hd).mpr hproj

-- @supports drop:extension
-- @proof drop:rational | 11732 | standard
/-- A real solution of a rational homogeneous system with designated
nonnegative coordinates is a finite convex combination of rational solutions. -/
theorem rationalSolutions {m n : ℕ} (A : Fin m → Fin n → ℚ) (J : Set (Fin n))
    (x : Fin n → ℝ) (h : ∀ i, ∑ j, (A i j : ℝ) * x j = 0) (hx : ∀ j ∈ J, 0 ≤ x j) :
    x ∈ convexHull ℝ {y : Fin n → ℝ | ∃ q : Fin n → ℚ, (∀ j, y j = q j) ∧
      (∀ i, ∑ j, A i j * q j = 0) ∧ ∀ j ∈ J, 0 ≤ q j} := by
  apply Session5.rationalHull x (Finset.univ.image x)
  intro f _ hpos hr
  choose q hq using hr
  refine ⟨q, hq, fun i => ?_, fun j hj => ?_⟩
  · have he := congrArg f (h i)
    simp only [map_zero, map_sum, Session5.linear_rat_mul, hq] at he
    exact_mod_cast he
  · have he : 0 ≤ f (x j) := by
      rcases (hx j hj).eq_or_lt with h0 | hp
      · rw [← h0, map_zero]
      exact (hpos _ (Finset.mem_image_of_mem x (Finset.mem_univ j)) hp).le
    rw [hq] at he
    exact_mod_cast he

-- @supports nv:theorem
-- @proof drop:extension | 11716 | research
/-- Reduce the effectivity assertion to surjective maps over uncountable
algebraically closed extensions, allowing a small factorialization there. -/
theorem reduceField [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hr : InRange p X) (hπ : ProjectiveOver π) (hx : QFactorial X) (K B : Divisor X)
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (ih : ∀ (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L] [Uncountable L] [CharP L p]
      (T V : Variety L) (f : T.S ⟶ V.S), InRange p T →
      topologicalKrullDim T.S = topologicalKrullDim X.S → ProjectiveOver f →
      Function.Surjective f → QFactorial T → ∀ A G : Divisor T,
      KltPair A G → Big f G → PseudoEffective f (A+G) → EffectiveOver f (A+G)) :
    EffectiveOver π (K+B) := by
  refine reduceRegular hp hr hπ hx hk hb hd fun W V f hr hdim hf hs hw A G hg hk hb hd => ?_
  obtain ⟨L,hL,hA,hc,hu⟩ := ScalarExtension.largeField k
  have : CharP L p := charP_of_injective_ringHom (algebraMap k L).injective p
  exact ScalarExtension.effective L hr hf hs hw A G hg hk hb hd
    (fun T U g ht he => ih L T U g ht (he.trans hdim))

end BCHM.NV
end
end

