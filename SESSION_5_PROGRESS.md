# Session 5 — Nef reduction, nonvanishing and final assembly

## Integration on 19 December

The six assignments now use corrected hypotheses under the original
theorem names. The table below records what is needed in each case.
[InductionSteps](BCHM/InductionSteps.lean) and [Induction](BCHM/Induction.lean)
assemble the bounded program. [Main](Main.lean) uses it for item 191,
with the statement unchanged. Its shared definitions live in
[Definitions](BCHM/Definitions.lean) so earlier proofs can import them independently.
The [integrated build and proof audit](INTEGRATION.md) passed. The only admission is the external log resolution theorem.

## Historical session report

Numbering follows [sessions/5.md](sessions/5.md). Lean 4.37.0-rc1.
The table counts written proof bodies, including assemblies that still depend
on open lemmas. Item 191 remains frozen pending integration of all five sessions.

**Parallel work closed. 184 of 190 intermediate bodies filled.** The six incorrect statements
are preserved with their original admissions as requested. Each has a
separate corrected proof. Their counterexamples are discussed below.

| File | Filled | Open or reserved |
|---|---|---|
| NefReductionSteps | 1–6, 8–15, 17–21 | 7, 16 |
| Moving | 22–33 | — |
| FibreSeparation | 34–42 | — |
| Quotient | 43–50 | — |
| NefReduction | 51–84 | — |
| NumericalDescent | 85–88, 90–94 | 89 |
| FixedParts | 95–104 | — |
| LimitSteps | 105–114 | — |
| DropBase | 115–125, 127–128 | 126 |
| Nonvanishing | 129–130, 133–144 | 131–132 |
| Bridge | 145–170 | — |
| InductionSteps | 171–179 | — |
| Induction | 180–190 | — |
| Main | — | 191 |

### Corrections used in place of the six original statements

| Item | Separate proof | Scope |
|---|---|---|
| 7 | [genericMemberIffDomain and genericMemberGeometric](BCHM/Session5/Member.lean) | The tensor square is a domain. The application uses geometric independence. |
| 16 | [graphFibreNormal](BCHM/Session5/TrivialImage.lean) and [graphFibreNormalOpen](BCHM/Session5/TrivialOpen.lean) | Normality on a neighbourhood of the projected fibre suffices. |
| 89 | [traceOfDifferenceIff, traceOfDifferenceQFactorial and traceOfDifferenceRegular](BCHM/NumericalDescent.lean) | On normal X the pushed difference must be real Cartier. This holds for ℚ-factorial X. |
| 126 | [identityProblemProjective and identityProblemIff](BCHM/Session5/Reserve.lean) | The total space is projective over the field. |
| 131 | [comparePartsAlgClosed and comparePartsIffAmple](BCHM/Session5/PartsComparison.lean) | The application has algebraically closed base. The criterion isolates the required ampleness over any field. |
| 132 | [tiltAtUniquePlace and tiltAtPlaceCriterion](BCHM/Session5/Tilt.lean) | Away from S, every coefficient after subtracting ηH is strictly below one. |

## Verification and outstanding dependencies

- The count is by original assignment. Across 409 Session 5 files the
  source scan found six direct admissions, no new axioms, no use of the
  main theorem, no missing BCHM imports and no cycle through a Session 5 file.
  None of the six original admissions is called by another Session 5 proof.
  Main.lean passed its frozen checksum. Shared inventories are unchanged.
- Some proofs moved to Session5 to keep imports acyclic. See MovLate (33,
  48, 50), MovWitness (41), Incidence (65), Sequence (115), FiniteBase
  (116), Late (117) and Traces (135, 137). Item 125 follows 143 in
  Nonvanishing.lean so the auxiliary induction can use the drop lemma.
- A targeted Lake build through Induction succeeded on an earlier snapshot.
  Its interim audit of 84 names found 53 with only standard axioms, 12
  reaching outside admissions, 18 reaching then-open local lemmas and
  one stale statement (102). No axiom beyond propext, Classical.choice,
  Quot.sound and sorryAx appeared. A fresh build and audit are still needed.
  Parallel edits invalidate cached imports. The combined checks below
  elaborate proofs together and sometimes supply separate results by their
  signatures. They do not certify each file's own imports or axiom closure.
  The latest targeted Lake build reported that Session 1's
  BCHM/Numerical.lean changed during the build. The cache check also
  found stale modules in the other sessions, including
  BCHM.Session4.ExDimension. A clean integrated build remains unverified.
  To build all Session 5 files after the shared rebuild,
  the targets are BCHM.Induction, BCHM.NefReduction,
  BCHM.Session5.MatrixPositive and BCHM.Session5.TrivialOpen.

### Nef reduction and the quotient

- The combined checks of 1 and 69 using separatingMembers reached only
  Applications.projectiveStein and Applications.spreadIrreducible.
  Item 69 uses geometrically integral generic fibres, bypassing 7.
  With separation and properness of the constant subfield supplied, the
  check of 66–69, row descent and the exact criterion for 7 was clean.
  Rows, Fresh, Specialization and TensorRelations passed Lake.
- Items 12, 56, 59 and 60 passed together with the slicing statement from
  DesSlicing supplied. Items 14–15, 17–18, 51–54, 57 and 61–64 passed
  combined checks. The reduction and smooth-curve check took slicing, the
  null quotient, mixed limit and very ample powers as inputs. Item 63
  reached only Applications.regularLocus. Item 57 uses graphFibreNormal.
- The projection and pencil proofs in 19–20 passed combined checks.
  The numerical argument used mixedNef and the separate volume input
  reached nefCurveCriterion. The wrappers of 20–21, 55 and 70 passed
  with growth and very ample powers supplied. Surface.lean passed alone.
- For 30, the generic chain proof uses the maximal locus and descent of
  its rows up to purely inseparable powers. Links.onFibres passed with
  only projectiveStein and spreadIrreducible open in that snapshot.
  The stale admission for 25 used in the check of 54 was resolved by
  the separate audit of 25, which found only standard axioms. The ten
  MovField modules from MovFieldJet through MovFieldPairs and MovJet
  passed additional standalone checks.
- For 41, choose the weighted sum before taking the two points. Work on a
  common resolution and estimate the two point ideals separately. The
  final proof passed with descendFreeLimit, existsSeries, allowance, model
  and dimensionNatural supplied. The series and allowance proofs passed
  separate checks. Item 33 uses extraction, cone, length and model results.
- All seven matrix modules for 72 compiled separately. The wrapper of
  75 passed with section finiteness supplied. Items 58, 73–74 and 80–81
  passed with only standard axioms. Item 84 passed with the matrix, ample
  power and family results supplied, reaching degreeRestriction.
- For 77–83 the joint degree, Jacobian and see-saw check took three BCHM
  inputs, 15 Stacks declarations and Picard smallness. The family and
  extension arguments passed separately. Lake built Curves.NormalRegular.
  The PicardJacobian, AbelianVarietyProjective and SteinFactorization.Contraction
  paths together still had 5,658 uncached modules at the last scan.

### Descent, nonvanishing and assembly

- Numerical descent uses 85 and 88–91 with traceOfDifferenceRegular.
  The combined check of 88 included the Stacks norm formula and used
  only standard axioms. The check of 90 included the connected-fibre
  argument with the general Stein theorem
  `geometricallyConnected_toNormalization_of_isProper` supplied.
  The matrix correction in 91 and the base-ideal application in 130
  passed with only standard axioms.
- The DropBase wrappers passed combined checks with upstream helpers
  supplied. The proof of 117 works in arbitrary characteristic. Item 136
  uses a fixed ample twist on the normalized base, of degree zero on
  vertical curves. The joint check of 115–116, 122, 125, both corrections
  for 126, 128, 135, 137 and 141–144 included the moving-base lemmas,
  proper graph argument, compactification, pseudo-effectivity descent
  and extension to an uncountable field. It included the proofs of
  PositivePart.raise, modelOnIntermediate and reduceStrict, with no
  added signature assumptions. Items 131 and 132 are bypassed.
- The current proofs of fixedOnGraphOverField and comparePartsIffAmple
  passed together, reaching only Applications.blowupModification in the
  snapshot. The algebraically closed case also reached compactBase and
  ampleConeCriterion. The general-field proof needs the current versions
  of DesFreePull and DesSource. Older builds impose IsAlgClosed there.
  DirAmple, DesFreePull, DesSource, FixedParts and PartsComparison
  passed standalone checks in that order against the local snapshot.
- Items 133 and 134 passed together with the proof of the uniform
  order bound. Only degreeRestriction was open in that snapshot. The
  check of 139 used only the three standard axioms. Items 138 and 140
  passed with MovingJet.smallCost and Session3.resolvePencil supplied.
- Item 142 reached only Applications.projectiveStein. Item 143 used
  older cached versions of some moving and quotient lemmas and reached
  BPF.birationalConnectedness.
- The joint check of all 26 bridge proofs (145–170) found 13 with
  only standard axioms. The other 13 reached seven external admissions
  in the snapshot, namely numericalLattice, compactBase, ampleConeCriterion,
  birationalPositivity, nefCurveCriterion, kltSmallAddition and
  Applications.projectiveStein. CanonicalTarget, JointStein and Bridge
  also passed standalone checks. InductionSteps and Induction passed
  standalone checks against local snapshots.
- The same joint check connected nonvanishing and the bridge to 171–190.
  Nine of those 20 used only standard axioms. Across the 59 declarations
  audited, 22 used only standard axioms. The rest collectively reached
  35 admissions in other sessions and 15 older Session 5 admissions in
  the imported snapshot. The latter were 25, 28–30, 35–36, 41, 48,
  109, 111, 113, 117, 146 and 153–154. All 15 have proof
  bodies in source. None of the six preserved admissions was reached.
  Of the 35 outside declarations, direct admissions remained in
  numericalLattice, ampleConeCriterion, Foundations.localizeDualizing,
  ExceptionalSteps.infiniteRun, prepareSmooth and BPF.connectedFloor
  at the source check. Other declarations can still depend on open proofs.
  Extraction, lengths, effective models and freedom remain interfaces.
  In the current import graph ShortCurve, Effective and BasePointFree
  reach NefReduction independently of Nonvanishing and Induction.

## Item 7 is false as stated

The field condition in `Incidence.geom` says that K is relatively algebraically
closed in E. The conclusion `GenericPair` would embed E ⊗_K E in a field.

Take an algebraically closed uncountable k of characteristic p and let B be
affine 3-space with K = k(a,b,c). Over the affine t-chart of P¹_B impose
u^p = a t^p + b and v^p = a t^(2p) + c. Glue to the chart with coordinates
1/t, u/t, v/t², using the equations divided by t^p and t^(2p). This gives a
finite free cover on each chart, integral on the first by elimination of b,c
and integral on the other by flatness and density of the overlap. Thus
T → B is flat and projective. Evaluation at t maps to X = P¹ over a point.
Every closed fibre has reduction P¹ by taking p-th roots of the coefficients,
and evaluation there is the identity. Use identity graphs with polarizations
O(1)/(i+1). The indicated curves are null. Take Ω to be an algebraic closure
of k(s₁,s₂,…) in independent variables. The identity family P¹ over a point
gives an edge between the embeddings t ↦ s₁ and t ↦ s₂. This endpoint
attains dimension one, the upper bound for every endpoint on P¹.

Here E = k(a,t,u,v). If w in E is algebraic over K then w^p lies in K(t)
and is algebraic over K, hence belongs to K. Differentiation in a fixing
t,u,v kills w^p. On K this derivative is ∂a − t^p ∂b − t^(2p) ∂c, so all
three partial derivatives vanish and w^p belongs to K^p. Thus w belongs to K.
But in any two copies over K one has
v₂ − v₁ = (t₂ + t₁)(u₂ − u₁) by taking p-th powers. This contradicts
linear disjointness since 1, t, u, v−tu are K-independent
(the chart is free on u^i v^j with 0 ≤ i,j < p).
The implication from these two power equations and the four-function
independence to nonexistence of the pair is formalized in
`noGenericPairOfPowers`. It passed with only standard axioms.

`BCHM.NR.genericMemberIffDomain` in Session5/Member.lean proves that
the conclusion holds exactly when E ⊗_K E is a domain. A single
independent pair on F suffices at every maximal endpoint. The proof of
`relationOverConstants` uses minimal support and Frobenius descent without
assuming separability. The combined
check of the criterion used only the standard three axioms.
RelativeConstants.lean and TensorDomain.lean also passed standalone Lean checks.
A geometric repair is to use geometrically integral generic fibres for
incidences, passing to a reduced model after inseparable base change first.
The construction of geometric incidences for this purpose is in
Session5/Incidence.lean. No shared definition has been changed.
The proof of item 69 now uses only the geometric version.

## Item 16 requires control of Cartier equations on X

The following is a mathematical counterexample, not a formalized one.
Over ℂ take the projective cone over a plane cubic E embedded by 3[0].
Let σ be inversion, extended linearly to the cone and fixing the vertex.
Blow up two smooth points exchanged by σ, one on each ruling for p and
−p, with p of infinite order. Write D for this normal surface, R₊, R₋
for the strict rulings and F₊, F₋ for the exceptional curves. Write W for
the resolution of the vertex, with exceptional elliptic curve E.

Use Weierstrass coordinates [X:Y:Z:W] in which σ negates Y and fixes
the other coordinates. Choose three independent linear forms aᵢ in
X,Z,W so that the six hyperplanes aᵢ ± Y = 0 avoid the vertex and
the two centres. Pinch D by identifying σ-orbits along the reduced
union of the two strict rulings and these six sections. Denote this
union by Z. Off this union, when Y ≠ 0, the three ratios
(aᵢ+Y)/(aᵢ−Y) determine all three aᵢ/Y and hence the cone point.

Explicitly, take a σ-linearized very ample bundle on D (tensor a very
ample bundle with its translate). In its section ring S use the graded
subring of sections invariant on Z. This contains the invariant ring
and is finite over it, giving a projective integral X with finite
normalization ν : D → X. Invariant affine charts give the same subring
description by localization. The ideal of Z lies in the subring, so ν
is an isomorphism off Z and σ acts trivially on its image νZ.

Let L = ν₊(F₊ − F₋), where ν₊ denotes cycle pushforward. This is Cartier
in the frozen definition. Trivialize F₊ − F₋ semilocally above a point of X
and use that rational equation downstairs. Orders downstairs are the sums
of branch orders weighted by residue degrees, by the length formula for
a finite normalization. In particular σL = −L.

The definition of degree gives zero for *every* parametrized curve.
If σ fixes its map, applying σ to local equations shows that the set
of possible restriction degrees is symmetric. It is also closed under
real affine combinations. Its real infimum is zero whether the set is
empty, a singleton or unbounded below. Otherwise the generic point is
outside νZ and the normal source curve lifts to D by properness. Unless
the lift lies on an F, some ℓ/σℓ is nonconstant there by the choice
of pairs. This rational function has Weil divisor zero downstairs and
nonzero order at some point on the curve. For the zero divisor take
generic equation 1 and use this function just at that point, using 1
elsewhere. This is an allowed restriction of zero of nonzero degree.
For a lift onto F₊ or F₋ use instead a semilocal equation of R₊ − R₋
at the transverse intersection with the ruling, away from the vertex.
Again the restriction degrees, if nonempty, are unbounded below. Hence
L is AbsNef.

Use both targets and U equal to the point, the identity graph on X and
the modification W → X. On W a valid restriction is
F₊ − F₋ + R₊ − R₋, using strict transforms. Use generic equation 1,
opposite branch orders along the pinched rulings and equation 1 over
the vertex. This divisor is pulled back from [p] − [−p] on E and is
numerically trivial. Any integral closed subscheme with support all of X
is X itself since X is reduced. A finite normal birational model of that
fibre is its normalization, so every choice gives D over X.
On D any restriction, modulo real principal divisors, must equal
F₊ − F₋ + a R₊ + b R₋ plus a real combination of the auxiliary
hyperplanes, by the equations off Z. Numerical triviality on F₊ and F₋
forces a = 1 and b = −1. Real Cartierness at the vertex requires
a[p] + b[−p] to be a real multiple of 3[0] in Pic(E) ⊗ ℝ, by restricting
the pullback to the exceptional E of self-intersection −3. Comparing
degrees forces this multiple to be zero, whereas 2p is nontorsion.

Adding IsNormal X.S suffices, as in Session5/TrivialImage.lean. In fact
`graphFibreNormalOpen` in Session5/TrivialOpen.lean uses only normality on
an open neighbourhood of the image of the chosen fibre. Its combined
check included both Stacks lemmas and openCartier. Only degreeCover and
Foundations.liftCurve were open in that snapshot.
The original statement is unchanged.

## Item 89 needs control of the pushforward

In `traceOfDifference` the source X is described as regular in the comment.
No such condition is imposed on X by the statement or `DescentDiagram`.
Take a nodal rational projective cubic times the projective line for X over
an algebraically closed field. Let W = P¹ × P¹ be its finite normalization,
V = Z a point, main = W, resolve the identity and g the structure map.
Here r = 2. Every prime of W maps to a prime of X, so the exceptional
conditions hold and G = 0 works for the polarization of the finite map.

Choose the coordinate t on the first P¹ with zero and pole the two branches
of the node. P = div(t) is numerically trivial. For `ClosedMovable`,
write an arbitrary ample A as a positive real combination of ample
Cartier divisors. Replace each summand by a globally generated positive
multiple and divide its coefficient by that multiple. Subtracting the
resulting sum from P + A leaves the principal divisor P. Take a Segre
hyperplane for H and B = L = 0. The first clause of `FibreAverage` applies.
But `PushesTo` would require the same coefficient at the node times P¹ to
equal both 1 and −1. Normality would rule out this particular example.
The coefficient obstruction is proved in `noPushesToOfUnequalCoefficients`.
For normal X, every prime on X has a unique strict transform, so the
coefficients determine the pushforward. The new `traceOfDifferenceIff`
shows that real Cartierness of that divisor is necessary and sufficient.
`traceOfDifferenceQFactorial` discharges this condition on a normal
ℚ-factorial X. The assembly uses `traceOfDifferenceRegular`, matching
the intended application. The original statement is unchanged.
The combined check of these three proofs supplied three projection
results separately. Its audit reached only the cached admission in
`Applications.spreadIrreducible`, which now has a proof in source.

## Item 132 is false as stated

For `tiltAtPlace` let X = Z = P¹, f = id, S = [0], B = [∞],
K = −[0]−[∞], H = P = 0 and m = η = s = 1. The two reduced points
are disjoint and the pair is plt. All the vertical and linear equivalence
conditions hold. The tilted boundary is S/2 + [∞], which still has a
coefficient one, so it is not klt. The definition of plt in BCHM/Basic.lean
requires positive discrepancies only at exceptional primes. The needed
additional condition is (B−ηH)(R) < 1 at every prime R other than S.
It follows from the unique floor assumption in the intended application.
`tiltAtPlaceCriterion` proves the equivalence in Session5/Tilt.lean.

## Item 126 fails on a nonproper variety

Take X = U = the affine line, π the identity, K = B = 0 over an
algebraically closed field of characteristic p > 5. The zero divisor is
relatively ample for the identity (use the section 1 on each affine
open), so the boundary is big and the adjoint pseudo-effective. X is
smooth factorial, and the pair is klt. A LimitProblem for the identity
would give a VeryAmple divisor on X. The definition in Types/Quotient
requires a finite generating system whose ratios generate the full
coordinate ring on *each* affine nonvanishing locus. These maps glue to
a closed immersion into projective space because the standard affine
charts cover it. This would make the affine line proper.

Projectivity of X over k is necessary and sufficient, by
`identityProblemIff` in Session5/Reserve.lean.
Item 144 now uses a compactification argument and the projective version
of 126. The strict open and resolution lemmas passed a combined check.
The relative positivity comparison, boundary extension, compactification
and strict reduction passed together. The check included the
Stacks proofs of the normal birational isomorphism and primality of regular
parameters. No shared definition was edited.

## Item 131 needs an algebraically closed base or a corrected degree

Let k be finite, W = V = P¹, f = id, U = Spec k, A = H = G = [∞],
E = B = L = Dᵢ = 0, tᵢ = 1/(i+2). Use the identity trace system with
P = T = H for every s. The ideal comparison holds for the identity.
Changing a Cartier frame by a principal divisor preserves the base
generators and multiplication by the local equation to power d preserves
the ideal.

Every parametrized curve C → P¹ is finite of some degree e. Pull back
a monic irreducible polynomial of degree r > e. Its zero divisor has
weighted degree er, each zero has residue degree at least r, so the
unweighted total is at most e. The unweighted pole multiplicity is at
least r. For the pulled-back function h, append the summand
`RestrictsCartier C.f 0 (div(h^N))` with coefficient one to any
restriction presentation, even an empty one. Take all equations of zero
equal to one and use h^N as the rational frame on the curve. The
unweighted sums are unbounded below. Thus the real sInf in Basic.degree
equals zero for every D on every C. Rank-zero CartierCoordinates satisfy
all the axioms, and convergence in those coordinates is automatic.
For the identity, `ProperRestriction` preserves the rational section
and forces L = Dᵢ = 0 coefficient by coefficient. The conclusion would
therefore make (tᵢ−1)H ample, although its ordinary degree is negative.

The application uses [IsAlgClosed k] as in items 102 and 103.
Session5/PartsComparison.lean contains this version. Over any field,
`comparePartsIffAmple` identifies the precise remaining condition as
eventual ampleness of the remainder on W after the proper restriction.
The general statement remains untouched.
