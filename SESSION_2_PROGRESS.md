# Session 2 · Resolution, adjunction and comparison

## Integration on 19 December

The two original assignments now have corrected statements and proofs.
[114](BCHM/Comparison.lean) requires the pencil marking to agree with
the map on the graph. [180](BCHM/Session2/Sections.lean) requires
normality, supplied by the wall model in [WallJets](BCHM/Session2/WallJets.lean).
The wall, sector and return proofs take the lower-dimensional program
explicitly. The sole external admission is in [ResolutionExternal](BCHM/Session2/ResolutionExternal.lean).
The [integrated build and proof audit](INTEGRATION.md) passed. The only admission is the external log resolution theorem.

## Historical session report

[Assignment](sessions/2.md) · 190 statements. Proof bodies complete under the clarified scope. The frozen main theorem is excluded from the proofs.

## Source checkpoint

188 bodies filled in source, 2 left open as requested (114 and 180). The one authorized external admission is separate. Full integration is pending. Numbers refer to the assignment. A filled body can still depend on an open lemma.

- Resolution 1–11
- Foundations 12–37
- Adjunction 38–51
- Dilution 52–59
- ComparisonStages 60–82, 84, 86–87, 89–92, 97–104, 106–107, 111–112, 116–118, 120, 130, 133, 135, 137, 141
- Comparison 83, 85, 93, 113, 119, 134, 136, 138–140, 143–144, 146–155, 157, 159–172, 174–179, 181, 186
- Session2/ComparisonEnvelope 94–96, 142, 145
- Session2/ComparisonSides 105, 108–110, 156
- Session2/ComparisonWall 121–122, 173, 182–183
- Session2/ComparisonReturn 128–129, 131–132, 158, 185, 187–190
- Session2/LowerComparison 88
- Session2/PencilFactor 115
- Session2/WallStages 123–127
- Session2/ResolutionCrossing 184

The later comparison files in the list above import Comparison. Keeping the envelope, wall and return arguments downstream avoids an import cycle. In 145 the program runs in dimension n on the normalized prime of an ambient variety of dimension n+1. No proof uses the admitted theorem in Main.

## Checks and dependencies

- The inventory scan located all 190 assigned declarations. The latest scan of the 544 Session 2 files found only these three admissions. The project import graph had no cycle or missing BCHM import. Combined checks use local snapshots and sometimes the exact statements of imported lemmas as parameters. They do not establish that each file builds. A complete project build and axiom audit remain pending upstream integration. The user permits finishing without waiting for the parallel sessions. A targeted Lake build of the fan modules encountered a type mismatch at Session1/ResidueApplication.lean line 30. The numerical geometry dependencies include several thousand unbuilt étale modules.
- 1 uses the single authorized admission Desingularization.logResolutionFFiniteField in Session2/ResolutionExternal. Its definitions and statement come from Desingularization/Statements.lean and Desingularization/Main.lean in the resolution files distributed by Bhatt and Kollár. Lake built the external module. The specialization passed a combined check. The source declarations are from [the distribution](https://www.math.ias.edu/~bhatt/resolutions/) via the [source mirror](https://github.com/CBirkbeck/resolutionOfSingularities/blob/main/Desingularization/Statements.lean). The comparison strictModificationOfBlowup uses only standard axioms.
- 12 uses Kummer exactness, the étale Picard comparison and compactly supported cohomology for the identity compactification. FoundationsPicardFrames passed a direct check. The wrapper passed with the classes theorem as a parameter. Separate checks of the Kummer argument, roots of unity and underlying abelian cohomology passed after correcting the characteristic lemma and the explicit transport from ℓ¹ to ℓ. They used parameters for unavailable inputs, including cohomology finiteness. The full FoundationsPicard application of compact-support finiteness awaits the étale imports. 30 compares degrees by moving a section and using its finite flat zero scheme. The 4,422-line combined check, including the underlying Stacks proofs and the final flatDegree invocation, passed. Its axiom check and the downstream check of 32 showed only standard axioms. The moving lemma also compiled independently.
- The latest combined Foundations check excluded 12 and 18, which use the new Picard calculation. Of the other 24, 22 reported standard axioms only. On this snapshot 16 and 27 inherited sorryAx via resolution and canonical divisor existence. Lake built Adjunction, Dilution, AdjunctionNormal, AdjunctionBoundary, AdjunctionPole and AdjunctionTwoFloors. The last combined check showed sorryAx for 38, 41, 43–45, 47–50 and 58–59. These use earlier results on resolution, degree, restriction and perturbation. The marked formula for 47 is independent of 42–43.
- 99 uses coherent dévissage and finite Frobenius. A joined check of keelerVanishing with the full Keeler.vanishing and Lattice.h1Zero proofs (including coherence, tensor comparison and the Čech differential) passed with the project options. All four axiom checks, including Lattice.coherent, reported only standard axioms. The import scan found no missing declarations in these helpers. The chain feeds 88, 135, 137, 141 and 172. Trace stabilization, the surface calculations for 103 and 138 and the frame construction in 140 passed combined checks.
- 113, 163 and 164 assemble a compatible pencil model. The valuation, integrality, divisor and chart calculations passed combined checks. Some checks used imported statements as parameters. 165 now uses pencilCandidateCompatible and pencilUpperCompatible, avoiding 114. Session 1 supplies the ample cone criterion. Sessions 3 and 5 supply the local flip, floor generation, joint Stein and section algebra results. Session 4 supplies zero_stratum in 127.
- The wall and sector arguments passed partial checks. WallJets and WallMorphism passed directly. WallBoundary passed a combined recheck after import corrections. For 122 these include framed sections, opposite models and curve lifting. For 131 the signed regrading, full fan centered at the pencil ray, adjusted left divisors, nefness, contraction and final semiampleness were checked in groups. The checks used parameters for some imported lemmas. The generation and return arguments through 190 need a common build, including the normalized sequence for 184.
- Prior checks reporting only propext, Classical.choice and Quot.sound include 2–3, 5–8, 11, 13–15, 17, 19–26, 28–37, 39–40, 46, 51–57, 69, 86–87, 98–99, 101, 110, 115, 134, 144, 160–161 and 169–170.

## Mathematical issues

The user specifically requested that the original statements of 114 and 180 stay open and that the corrected theorems be kept separate.

- 114, pencilUpper, has a marking problem. PencilModel.coord fixes the g-th power of the primitive coordinate but does not identify the map π on the normalized graph with the specified field identification. For example, over an algebraically closed field of odd characteristic take the small contraction of the zero section of Tot(O(−1)³ over P¹) to the vertex of the cone of rank-at-most-one 2×3 matrices. Use the first two fibre coordinates as floors, B = 0, ρ = −1, κ = 1, and P = Q the negative pullback of one point on P¹. Their cut Tot(O(−1)) dominates an affine plane. Each side target is the other small resolution of the 2×2 rank-one cone, with both weights the strict transform of P, zero boundary and unit ideal. Sections agree in every signed degree by forgetting one fibre coordinate. The cut target is the common plane with both weights minus a coordinate line. Take m = l = 2, z = 1. The normalized graph of w² with w = u/t also carries w as a map to the projective line. Upstairs this is the blowup of the cut. Over the vertex its exceptional surface P¹×P¹ contracts along the first ruling, giving a small rank-one map. The two strict transforms are fibres of w, so lowering both preserves relative anti-ampleness. The bundle is the plane times P¹. Compose its usual map to the base graph with w ↦ −w on the bundle, keeping field and ζ unchanged. This preserves coord but 1/(w−1) is regular on the inverse image of an affine neighbourhood of w = −1 and has residue 1/(ζ−1) with a pole at ζ = 1 above it, even for degree zero. Require the map on the exceptional function field to agree with field, as in PencilRoots.marking and generic. The intended existential comparison can choose the compatible map. The counterexample is a mathematical analysis, pending independent verification.

- For 114, pencilUpper_iff and pencilUpperObstruction in Comparison strengthen this analysis. The degree-zero bound alone forces agreement of markings. For any such pencil data with J.z = 1, J.g even and 2 nonzero in k, one allowed model fails the degree-zero bound. Changing ζ to −ζ preserves the power and both signed charts. The primitive monomial is regular at the image on the normal graph because its power is regular. Thus both markings cannot agree with its residue. These arguments passed combined checks using the signatures of geometric, affine_for_finite and the compatible model construction as parameters. The concrete ambient example above is not formalized.

- 180, transferToJet, is false. JetExample.counterexample in Session2/JetCounterexample passed a combined Lean check with standard axioms, using the applicable part of Session 3's ValNodal. On the nodal quotient of the affine line identifying 0 and 1 in characteristic zero, use two copies of the whole affine curve, P = 0, m = 1, L = 0. Write x = t(1−t), y = xt and z = x(1−t). The two sections y/z and −1 pass the jet test at a prime above x+2. Their difference x/z has negative order at the node, since yz = x³ and reflection gives equal orders for y and z there. The intended wall bases are normal. The separate transferToJetNormal in Session2/Sections compiles. JetAtPrimes sharpens this to DVR stalks on pairwise overlaps away from E. Its jet_iff_at_singular_primes gives exactly the remaining inequalities on a general scheme. The strengthened transferToJetInCodimensionOne passed a combined check with only standard axioms. The original is unchanged and counted as open.
