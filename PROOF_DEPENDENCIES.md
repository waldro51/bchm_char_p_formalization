# Dependencies of the cited proofs

**[Minimal results and incremental Lean effort](MINIMAL_DEPENDENCIES.md)** follows up on the reductions below. For each use it separates shared work from additional proof obligations and gives the current scope recommendation. This file traces the sources for the original proof routes.

**Three results account for much of the extra work** if one follows the original proofs verbatim. They are the short rational curve lemma of Cascini–Tanaka–Xu, the fibrewise semiampleness theorem of Cascini–Tanaka, and Keeler’s uniform vanishing theorem. The first is needed for the cone theorem itself. For the latter two there are promising reductions specific to this manuscript. I would test those before implementing general theorems on alterations and quotients.

This is a second pass through [the outside theorems in the first audit](EXTERNAL_DEPENDENCIES.md#outside-theorems-to-formalize). I traced each of the 13 source keys and the optional perturbation theorem to the original arguments, following citations further where the paper simply refers elsewhere. I distinguish a **source proof** from a **proposed reduction**. The latter is a mathematical suggestion to check, with no claim that it has been formalized. The stopping points are named theorems, standard background or inputs already identified in the first audit. This is not an exhaustive proof of every cited book result or a new Lean build.

The only allowed libraries remain mathlib, Axiom’s Stacks project and the accepted [Bhatt–Kollár resolution files](https://www.math.ias.edu/~bhatt/resolutions/). All references below are proof sources. A Stacks tag indicates a candidate starting point, with the hypotheses and translation to the project’s definitions still to check.

[Adjunction and surfaces](#1-adjunction-and-surfaces) · [Uniformity and Frobenius](#2-approximation-uniformity-and-frobenius) · [Rational curves](#3-rational-curves-and-generic-fibres) · [Semiampleness](#4-semiampleness-and-numerical-torsion) · [Perturbation](#5-optional-perturbation-theorem) · [Work order](#recommended-order-of-work)

## Where the dependencies enter §1 of the manuscript

[The two big cases](bchm.tex#L216) are a conditional theorem. The four assumptions are discharged within the paper, as ordered in [§23](bchm.tex#L12171). The following are important paths, not disjoint branches of the induction.

| Hypothesis in §1 | Internal source | Outside work on the path |
|---|---|---|
| 1. Small $\mathbb Q$-factorialization | [§18 extraction, empty prescribed set](bchm.tex#L8660), after the floor flips | Normalized adjunction, the different, uniform equations and resolutions, approximation by products, stabilization and nef-twist vanishing |
| 2. Numerical effectivity for big boundary | [§22 nonvanishing](bchm.tex#L10643), after effective good models | Volume comparison, families of curves, surface index theorem, flattening and perturbation. This branch drops out for the big-adjoint case of §1. |
| 3. Strict model from numerical effectivity | [§19](bchm.tex#L8909), after the cone theorem | Earlier branches for floor flips and extraction, plus the short curve input to the cone theorem |
| 4. Cone and base point freeness | [§18](bchm.tex#L8692) and [§20](bchm.tex#L9376) | Inseparable canonical comparison, short rational curves, nef reduction, semiampleness descent, numerical torsion and perturbation |

For the conditional proof alone, [lines 238–328](bchm.tex#L238) also need small crepant transform, openness of klt on a fixed support, rational polytopes, finiteness of integral numerical classes of bounded ample degree, joint Stein contraction and the rounded section algebra. One can start there with the four hypotheses as theorem arguments. No invocation of characteristic-zero BCHM is required to discharge them.

## 1. Adjunction and surfaces

### HW4 · Hacon–Witaszek, Lemmas 2.1 and 2.2

[Manuscript lines 519–543](bchm.tex#L519), [857](bchm.tex#L857) and [10509–10517](bchm.tex#L10509).

**Source proof.** [Lemma 2.1, pp. 5–6](https://arxiv.org/pdf/2009.02631v2#page=5) invokes [Kollár, Theorem 41, whose local criterion is Proposition 43](https://arxiv.org/pdf/1506.08738#page=15) to pass from connected punctured strict henselian local schemes to normality up to universal homeomorphism. It uses dlt surface theory in ambient codimension two. In higher codimension the proof cites preservation of normality under completion, including Popescu Lemma 2.7, and SGA 2, XIII.2, Theorem 2.1, applied to a Cartier multiple. Ordinary connectedness of the original divisor alone would miss geometric branches.

[Lemma 2.2, first part](https://arxiv.org/pdf/2009.02631v2#page=6) realizes a prime over the normalized stratum on a blowup and lifts the ideal to the ambient space. Normalize and arrange a transverse intersection with an ambient exceptional prime. Residue adjunction identifies the log discrepancies. This uses the realization of divisorial valuations, control of the good open, and effectivity of the different. The second part concerning the Cartier index of **every** divisor is stronger than the cited assertion. The Witt-vector discussion between the lemmas is irrelevant.

**Route with the allowed inputs.**

- Use [the markings in §2.2](bchm.tex#L385), [surface duality](bchm.tex#L5987) and the [two inclusions in §8](bchm.tex#L3803) early. At a bad ambient codimension-two point the strict transform on a marked resolution has all induced coefficients below one, since no lc centre has that generic point. Identify this restriction with the different on the normalized curve. For $D=0$ the inclusions force normality there. On the snc open it is immediate. Keep the boundary when only $K_X+S+B$ is known to be rational Cartier.
- Prove the higher-codimension implication by induction on local dimension. On the puncture the finite normalization map is already a universal homeomorphism. Over the strict henselization two distinct closed points in the finite algebra would give an idempotent decomposition. Check that both factors meet the puncture, using a nonzero local parameter acting injectively before and after flat base change. This would disconnect the puncture. This argument needs the finite normalization and geometric branch criterion, without the general theory of topological modifications.
- Relevant local Stacks sources include [0ECR](https://stacks.math.columbia.edu/tag/0ECR) and [0EG3](https://stacks.math.columbia.edu/tag/0EG3) for connectedness, [0C23](https://stacks.math.columbia.edu/tag/0C23) for completion, [04GG](https://stacks.math.columbia.edu/tag/04GG) for splitting finite algebras, [06DM](https://stacks.math.columbia.edu/tag/06DM) and [0GIQ](https://stacks.math.columbia.edu/tag/0GIQ) for branches and normalization. For the complete local route check the dualizing complex, dimension, completeness and punctured-spectrum hypotheses after strict henselization.
- The manuscript allows **real** boundaries. For arguments requiring rational data first keep the floor and good open fixed, express the Cartier condition on the finite support by rational linear equations, and impose the discrepancy inequalities on one marked resolution. Pass through rational points of the same face and use affine variation of residue adjunction. This step needs a proof even when the underlying source is $\mathbb Q$-factorial.

### Wal3 · Waldron, Proposition 2.7

**Small additional lemma once local restriction is available.** The [formula in §3](bchm.tex#L545) concerns one prime on the normalization of a unit divisor $S$. Its image has ambient codimension two. The relevant applications have $K_Y+S$ and each other boundary prime $B_i$ individually $\mathbb Q$-Cartier there. The paper already needs and proves the two ingredients for this case.

**Derivation from §6.** Work on the normal local surface $Y$ at that image. Choose $K_Y$ with a simple pole along $S$ and use its residue for $K_{S^\nu}$. At the chosen branch let $\theta$ be the coefficient of $\operatorname{Diff}_{S^\nu}(0)$ and $r_i$ the coefficient of $B_i|_{S^\nu}$.

1. Apply [restriction to a unit component](bchm.tex#L2312) to the **bare** rational lc pair $(Y,S)$ with marks $R_i=B_i$. Every integral linear combination of $K_Y+S$ and the $B_i$ is integral as a Weil divisor, so the fractional-part hypothesis upstairs is automatic. Equivalently use [§8](bchm.tex#L3803) with auxiliary boundary zero. Since $K_{S^\nu}$ is integral, downstairs this gives
   $$\left\{a\theta+\sum_i n_i r_i\right\}\leq\theta\qquad(a,n_i\in\mathbb Z).$$
   The bare pair is lc by removing effective $\mathbb Q$-Cartier summands from an lc pair, or plt by assumption in the inversion argument. The upper bound $\theta\leq1$ follows from [adjunction on a resolution](bchm.tex#L536), independently of the coefficient formula.
2. Reuse [the arithmetic at lines 2275–2284](bchm.tex#L2275). The rational numbers $\theta,r_i$ generate a finite subgroup of $\mathbb Q/\mathbb Z$ of order $m$. For $\theta<1$, it belongs to the representatives in $[0,1)$ and bounds them all. Hence $\theta=(m-1)/m$ and $r_i=l_i/m$ with $l_i$ nonnegative integral. A Cartier multiple of $B_i$ has positive order on any branch over its intersection with $S$, giving $l_i>0$ there.
3. Add back the actual, possibly real, coefficients by linear restriction. The answer is $\theta+\sum_i b_i r_i=(m-1+\sum_i b_i l_i)/m$. When $\theta=1$ and the full pair is lc, nonnegativity of the added terms and the lc upper bound force the answer to be one.

**Uses checked.** [Iterated adjunction](bchm.tex#L857) starts on a $\mathbb Q$-factorial model and takes a small factorialization before continuing. [The spread argument](bchm.tex#L8179) reuses this on finite diagrams. [Adjunction at a meeting](bchm.tex#L1896) explicitly assumes a rationally factorial lc model. [Inversion](bchm.tex#L5884) assumes only that $(X,S)$ is plt on a rationally factorial source before adding $B$. There $\theta<1$, and klt adjunction gives $\sum_i b_i l_i<1$, hence $b_i<1$ at a meeting without assuming ambient lc of $(X,S+B)$.

In Lean, move the restriction lemma and the elementary subgroup calculation before the first use of the formula. Neither requires the threshold theorem in which the arithmetic occurs. The substantive work in local duality and residue compatibility is shared with §§6 and 8. This argument makes no claim for the full generality where only the total adjoint is $\mathbb R$-Cartier.

**Alternative proof in the literature.** [Waldron, p. 4](https://arxiv.org/pdf/2303.00615v2#page=4) refers to the proof of [Birkar–Waldron, Proposition 6.4](https://arxiv.org/pdf/1410.4511#page=25), which leads to [Birkar, Propositions 4.1–4.2 and Lemma 4.3](https://arxiv.org/pdf/1311.3098v2#page=17). Only the local calculation is relevant. The project can omit this route entirely for the applications above. The work is on the local surface. It uses the different, numerical lc and plt, the coefficient-one case, the chain and endpoint description on the minimal resolution, negativity of the exceptional intersection matrix, and a determinant computation. The further references include [Kollár, *Singularities of the Minimal Model Program*](https://www.cambridge.org/core/books/singularities-of-the-minimal-model-program/BFD87F262E5174A425F12AD85270E0AA), §§2.25, 3.3, 3.35–3.35.1, 3.45, 4.2 and 4.5. Track rational approximation and affine dependence for real boundaries.

### TanS · Tanaka, Corollary 4.11

**Source proof.** [Tanaka, §§4.2–4.3](https://arxiv.org/pdf/1608.07676v4#page=20) runs through Lemma 4.9 and the dlt blowup, Theorem 4.7. That uses surface resolution, negativity (2.11), and the $\mathbb Q$-factorial surface MMP (4.5). The latter needs the cone theorem (2.13–2.14) and contraction (4.4), hence base point freeness (4.2), nonvanishing (4.1) and [relative surface vanishing (3.2–3.4)](https://arxiv.org/pdf/1608.07676v4#page=13). The proof refers further to Lipman, KMM and Kollár. Accepting resolution alone would leave most of this chain.

**Reduction at the only citation, [line 857](bchm.tex#L857).** A proper small birational morphism between normal varieties is already an isomorphism at all codimension-two points of the target. A positive-dimensional fibre at the generic point of a codimension-two subvariety would have a component whose closure has dimension at least $n-1$ by the dimension formula. It would give an exceptional divisor. Otherwise the map is quasi-finite nearby, hence finite by properness and an isomorphism by normality. Separately, at the generic points of the strata the target is snc, hence locally factorial. Push down a relatively ample Cartier divisor and pull back as at [833–836](bchm.tex#L833). Smallness gives equality, ruling out contracted curves there. This removes the need for Tanaka’s surface MMP for this use. It leaves intact the lower-dimensional construction of the small model.

## 2. Approximation, uniformity and Frobenius

### LM · Lazarsfeld–Mustaţă, Theorem 3.5 and Remark 3.7

**Source proof.** At [1131–1146](bchm.tex#L1131) pass to a Cartier progression and the blowup of the point over an algebraic closure. The series is complete there. [Theorem 3.3 and Remark 3.4](https://arxiv.org/pdf/0805.4559#page=23) suffice in place of the general graded-series version. The field observation in [Remark 3.7](https://arxiv.org/pdf/0805.4559#page=25) matters.

- Lemmas 1.3, 1.10 and 2.2 supply an additive flag valuation with one-dimensional leaves, linear bounds on values, and generation of the full lattice for a big complete series. Thus counting values computes dimensions.
- Proposition 2.1 and Theorem 2.3 identify the limiting volume. Proposition 3.1 and Lemma 3.2 compare it with the asymptotic size of sums of a single high-degree slice. This needs inner approximation of convex bodies and lattice-point asymptotics. In each large slice the **differences** must generate the full lattice to avoid a lattice-index factor. [Lazarsfeld–Mustaţă, §§2.1 and 3.1](https://arxiv.org/pdf/0805.4559#page=21)
- The cited combinatorics goes back to [Khovanskii, §3, Corollary 1 and Proposition 3](https://www.math.toronto.edu/~askold/1992-Faa-4-english.pdf#page=3). A useful lemma says that a single semigroup translate of the lattice points in a finitely generated cone lies in the semigroup, when it generates the ambient lattice as a group. Subtract integer parts of nonnegative real coefficients. Only finitely many lattice remainders occur. Write each as a difference of two semigroup elements and sum all negative parts to get one translating element.
- Return to geometry by identifying products with the coordinate ring of the image of the linear system. Use birationality for high divisible degrees, the Hilbert leading term, the base-ideal blowup, scaling by the progression and flat base change. The adjacent Hilbert–Samuel multiplicity estimate is separate.

### vdDS · van den Dries–Schmidt, §§1–2

**Source proof.** I checked the [original article, pp. 77–91](https://doi.org/10.1007/BF01388493), including the [system bound](https://gdz.sub.uni-goettingen.de/fulltext/PPN356556735_0076/00000088?_format=xml), [ideal bounds](https://gdz.sub.uni-goettingen.de/fulltext/PPN356556735_0076/00000092?_format=xml) and [proof instructions in Remark 2.11](https://gdz.sub.uni-goettingen.de/fulltext/PPN356556735_0076/00000093?_format=xml). The manuscript uses these at [1367–1418](bchm.tex#L1367) and [2160–2165](bchm.tex#L2160).

| Needed uniform statement | Proof inside the source | Further work |
|---|---|---|
| Bounded ideal-membership witnesses | Theorem 1.11 on inhomogeneous systems, via 1.1 and 1.8 | Flatness by the relation criterion of Bourbaki, induction on variables, monic coordinate change and division. Faithfulness uses the weak Nullstellensatz. |
| Bounded tests for primality | Theorem 2.10(i) via 2.5 | Lemma 2.2 on regularity of the extension of rational function fields, attributed to Roquette, including $p$-independence. Lemmas 2.3–2.4 control irreducibles of infinite degree and denominators in the induction. |
| Bounded numbers and generator degrees of associated primes | Theorem 2.10(iii) via 2.9(1) | Flat base change of associated primes, Bourbaki IV §2.6 Theorem 2, together with primality transfer. For minimal primes alone try 2.7(i) and the same transfer. |

**Lean consequence.** Distinguish $K[X]$, where $K=\prod_{\mathcal U}k_i$, from $\prod_{\mathcal U}k_i[X]$. The second ring contains elements of unbounded degree. Build the bounded-degree comparison and its compatibility with arithmetic, divisibility certificates and finite tuples. Remark 2.11 leaves the conversion to uniform bounds to the reader, following 1.6. The prime in the finite projection argument is **minimal** over the monic equations. Full primary decomposition and the normalization bounds of §3 can be omitted for that argument. Mathlib’s Łoś theorem does not by itself yield these polynomial bounds. The manuscript still needs its separate absolute regularity test and finite presentation of resolution witnesses.

### BB · Blickle–Böckle, Proposition 2.14

**Source proof.** [Proposition 2.14, pp. 11–12](https://arxiv.org/pdf/0909.2531#page=11) gives the short argument attributed to Gabber. For [3428–3435](bchm.tex#L3428) this can be one independent commutative algebra lemma.

For $C(r^q x)=rC(x)$, localization commutes with the images. The closed supports of consecutive image quotients form a descending chain. Localize at a generic point of the eventual support and replace $M$ by a late image. Then $M/C(M)$ has finite length, so $\mathfrak m^k M\subseteq C(M)$. For $x\in\mathfrak m^k$,

$$
x^2 M\subseteq xC(M)=C(x^qM)\subseteq C(x^2M).
$$

Thus every image contains $x^2M$. If $\mathfrak m^k$ has $b$ generators, every image contains $\mathfrak m^{k(b+1)}M$ by the pigeonhole principle. The remaining descending chain has finite length, a contradiction to nonempty stable support. Glue over a finite trivializing cover and check compatibility of the iterated twists. There is no need to develop Cartier crystals or import Hartshorne–Speiser.

### Kee · Keeler, Theorem 1.5 and Corollary 5.19

**Source proof.** The fixed kernel at [3436–3446](bchm.tex#L3436) is twisted by an unbounded family of nef bundles. [Keeler, §§4–5](https://arxiv.org/pdf/math/0108068v5#page=20) uses coherent filtrations, induction and reduction to an open in the base (4.1, 5.4–5.11), finite numerical generation (3.6), a finite-type-over-$\mathbb Z$ case (5.12), spreading (5.14), uniformity for numerically trivial twists using Kleiman’s boundedness and cohomology and base change (5.15), and hyperplane sections (5.16). Generation uses regularity (4.10, 5.19). The full proof includes de Jong alterations, the positive-characteristic Frobenius argument and a characteristic-zero branch. **Use the appended [erratum, E1.3, E2.4 and E2.5](https://arxiv.org/pdf/math/0108068v5#page=35).** The original Lemma 3.3 is false. The repair uses a finite faithfully flat base change in the alteration argument.

**Proposed reduction for this project.** Adapt [5.12 and Remark 5.13](https://arxiv.org/pdf/math/0108068v5#page=21) directly over an affine base of finite type over the perfect ground field. This also supplies uniform twists needed in CTX. Let $H$ be ample and $N$ any relatively nef line bundle.

1. Induct on closed support by coherent dévissage. On each integral $Y$ use descending induction on $i>0$, proving uniform vanishing for all fixed coherent sheaves in each degree. Start above the cohomological dimension.
2. Absolute Frobenius is finite. Choose a generically surjective map $F_*\mathcal O_Y\to H^a$ by generating a high twist of its coherent dual. Take $a>0$ divisible by $p-1$. The fixed cokernel has smaller support.
3. Tensor with $H^{m-a}N$. The kernel in degree $i+1$ and the cokernel in degree $i$ vanish by the two inductions, uniformly for large $m$. Finite pushforward and projection formula give a surjection of additive groups
   $$H^i(Y,H^{p(m-a)}N^p)\twoheadrightarrow H^i(Y,H^mN).$$
4. Set $c=pa/(p-1)$. For $m>c$ the exponents grow, so this iterates from $H^i(Y,H^c(H^{m-c}N)^{p^e})$. For each fixed $m,N$ the latter vanishes eventually by Serre, since $H^{m-c}N$ is ample over the affine base. The starting threshold was independent of $N$.
5. Surject sums of negative twists onto an arbitrary coherent sheaf and use degree $i+1$ for its kernel. Deduce generation via a very ample power and regularity, treating finitely many residue classes. Relevant Stacks starting points are [0B5T](https://stacks.math.columbia.edu/tag/0B5T) and [08A8](https://stacks.math.columbia.edu/tag/08A8).

This would avoid both the alteration argument and a dependency on Picard boundedness at this stage. The proof still uses ample plus nef, coherent dévissage and the finite Frobenius projection formula.

### Cut · Cutkosky, Theorem 2.4

**Source proof.** [Cutkosky, pp. 6–7](https://arxiv.org/pdf/1304.1218#page=7) refers to Lazarsfeld, *Positivity I*, Corollary 2.2.45 and Lemma 2.2.37 for the section estimates, Propositions 2.2.41 and 2.2.30 for numerical invariance and scaling. Additional inputs include Bertini over infinite fields and finite dimensionality of $N^1$ via Kleiman and field descent. The general version treats finite fields by $k(t)$ and proper varieties by Chow’s lemma. Here the generic field is infinite and the varieties are projective. Equation (3) gives degree $d$ homogeneity for volume. The degree-one wording in Theorem 2.4 conflicts with it.

**Proposed replacement at [11083–11097](bchm.tex#L11083).** Work on the fixed generic fibre $Z$ of dimension $d>0$, with very ample $A$. The manuscript has [NV.2](bchm.tex#L10798), $a^*(M+sA)=b^*L_s+F_s$ with $F_s\geq0$, and $L_s^d\geq c>0$ for a sequence of rational $s\downarrow0$.

- Approximate $M+\tfrac32sA$ in a fixed finite Cartier span by a rational $D_s$ such that $D_s-(M+sA)$ and $M+2sA-D_s$ are ample. On the varying model take rational ample $L'_s$ slightly below $L_s$, with ample difference and $(L'_s)^d\geq c/2$.
- Then $a^*D_s-b^*L'_s$ is rational and real linearly equivalent to an effective divisor. Solve the finite rational linear system for a rational effective representative. Multiplication by its section, birational pullback and ample Hilbert growth give $h^0(Z,mD_s)\geq cm^d/(3d!)$ for large sufficiently divisible $m$, depending on $s$.
- On a fixed hyperplane $T\in|A|$ bound $h^0(T,(mD_s-jA)|_T)\leq C m^{d-1}$ uniformly for $0\leq j<3sm$. The coefficients in the fixed span are bounded by a constant times $m$. Embed into a fixed linear multiple of $mA|_T$ by multiplying sections of high twists of the signed generators avoiding all associated points of $T$. Apply the Hilbert polynomial.
- Removing $3sm$ hyperplanes costs at most $3sC m^d$ sections. For small $s$ one survives, so $D_s-3sA$ is rationally linearly effective and $M-(D_s-3sA)$ is ample. This is the required bigness contradiction.

This targets just the implication used in §22. It leaves the jet-series approximation in §5 as a separate dependency.

## 3. Rational curves and generic fibres

### TanI · Tanaka, Theorem 1.1

**Source proof.** At [8812–8831](bchm.tex#L8812) the needed direction is $f^*K_G\sim K_{G'}+C$ with $C\geq0$ on the relevant regular opens. [Tanaka, §§2–4, especially Theorem 4.2, Steps 1–2](https://arxiv.org/pdf/1502.01381v4#page=10) supplies it.

- Proposition 3.4 and Lemma 4.1 construct a finite tower using purely inseparable extensions of degree $p$, integral base changes, normalizations and enlargement of the constant field. This reaches geometric reducedness with control of the final normalized reduction. One cannot just apply the conductor formula to a nonreduced base change.
- Lemma 2.7 handles a finite change of constant field by duality. Theorem 2.9 uses Cohen–Macaulay dualizing sheaf base change, citing Conrad 3.6.1 or Lipman–Hashimoto 4.4.3. Proposition 2.10 cites Reid 2.3 for the Gorenstein normalization formula. Its algebraic content is finite duality and the identification of $\operatorname{Hom}_A(\bar A,A)$ with the conductor. This explains the sign of $C$. [Tanaka, §2](https://arxiv.org/pdf/1502.01381v4#page=8)
- Glue the corrections, handle codimension two and pass from the perfect closure to the algebraic closure by separable extension. Keep the actual constant field from the Stein factor. The step detecting when the correction is nonzero and Tanaka’s MMP applications can be dropped.

### CTX · Cascini–Tanaka–Xu, Theorem 2.9 and Lemma 5.3

**Nef reduction.** [CTX Theorem 2.9](https://arxiv.org/pdf/1305.3502v2#page=9) states the uncountable algebraically closed, real-coefficient form. It refers to [Bauer et al., Theorems 2.1, 2.4 and Proposition 2.5](https://arxiv.org/pdf/math/0106147#page=2), stated in the complex setting. The extension to positive characteristic must be implemented algebraically. [Witaszek, §§2.2–2.3](https://arxiv.org/pdf/1711.04380#page=9) identifies the chain-quotient results from Kollár, *Rational Curves*, IV.4.13, 4.16 and 4.17. The steps are to parameterize degree-zero curves by countably many proper families, form the quotient by chains with a proper morphism over a dense open, and propagate numerical triviality along chains by cutting to surfaces and applying the index theorem. Check the real-divisor version on these surfaces. The manuscript uses the theorem directly at [9890–9919](bchm.tex#L9890) as well as inside the short curve proof. Share incidence and surface arguments with [§22](bchm.tex#L11100). The [nef reduction audit](NEF_REDUCTION.md) explains how to obtain properness on an open from that rational quotient and gives the revised estimate.

**Short rational curve.** The [bend-and-break summary](MINIMAL_DEPENDENCIES.md#the-remaining-bend-and-break-theorem) explains how to avoid the general deformation estimate in item 3 below. [CTX Lemma 5.3](https://arxiv.org/pdf/1305.3502v2#page=23) is used at [8833–8847](bchm.tex#L8833) for a single rational curve on the normalization of a reduced geometric generic fibre. There are three substantial prerequisites.

1. **Maximal nef dimension implies bigness for this adjoint.** [CTX Theorem 1.4, proof in §5.1](https://arxiv.org/pdf/1305.3502v2#page=20) separates two very general points. It adapts Lemmas 2.2 and 2.4, Propositions 3.4–3.5 and Theorem 3.8. Formalize index adjustment away from $p$ (the argument of 4.1 uses Hacon–Xu 2.13), Hilbert–Samuel estimates and high-order sections, local Frobenius trace and cutting down the common vanishing locus, simultaneous Diophantine approximation (BCHM 3.7.7), and uniform Fujita vanishing. These uses of HX and BCHM are auxiliary lemmas. The conclusion requires no klt assumption.
2. **Nef reduction** then gives a positive-dimensional very general proper fibre when the adjoint is nonbig.
3. **Quantitative bend-and-break** is the Miyaoka–Mori estimate cited as Kollár II.5.8. A detailed proof is [Debarre, 6.12, Proposition 7.6 and Theorem 7.7](https://www.math.ens.psl.eu/~debarre/M2.pdf#page=73). It needs the dimension bound for deformations of maps fixing marked points, Riemann–Roch on a smooth curve, Frobenius precomposition, and the surface argument for a moving family with fixed points, including resolution of indeterminacy by point blowups and intersection inequalities. Existence of one such curve suffices. The manuscript already explains specialization of a parametrization. This avoids the full covering-family descent through RatCurves.

**How far the HX and BCHM citations go.** [Hacon–Xu, Lemma 2.13](https://arxiv.org/pdf/1302.0298#page=10) is an index computation. First make $B$ rational with $K_X+B$ rational Cartier by approximation in the rational affine constraints, absorbing the change in the ample part. Choose $E\geq0$ with $E-K_X$ Cartier by twisting a canonical sheaf. Write $mp^{e_0}(K_X+B)$ Cartier with $p\nmid m$. For large $e$ put $D=(B+E)/(p^e-1)$. Then $m(p^e-1)(K_X+B+D)=mp^e(K_X+B)+m(E-K_X)$ is Cartier. Keep the two points away from the added support. CTX uses the argument at two smooth points in §5.1, so one need not assert global strong F-regularity of this pair.

[BCHM, Lemmas 3.7.6–3.7.7](https://arxiv.org/pdf/math/0610203#page=42) use density in a torus, then approximation in all orthants and convexity. A shorter proposed route to 3.7.7 uses [the manuscript’s recurrence argument](bchm.tex#L3549). Work on the smallest rational face containing $v$. Consider all small errors $e=mv-u$, with $m$ sufficiently large and divisible by the specified $k$, $u\in k\mathbb Z^d$, and $\|e\|<\alpha$. Reduce $\alpha$ so the integral equations of the face force $u/m$ into its affine span, and take $m$ large enough for the other inequalities. Recurrence modulo $k\mathbb Z^d$ gives errors $e_j\to0$ with arbitrarily large admissible $m_j$. For any fixed error $e$, the differences $e_j-e$ are admissible eventually and approach $-e$. Choose a basis from the errors for their real span. The convex hull of the basis and sufficiently close approximations to its negatives contains zero in its relative interior. In zero span one exact return suffices. Reweight a convex relation among the errors by their denominators to express $v$ as a convex combination of the approximants.

**Point to check in the printed argument.** [Theorem 2.9](https://arxiv.org/pdf/1305.3502v2#page=9) gives triviality on a *very general* fibre. [Lemma 5.3](https://arxiv.org/pdf/1305.3502v2#page=23) uses triviality on *any* fibre of the compactified graph. The latter does not follow just by quoting the former.

**Proposed way around that step.** Let $L=K_X+B+A$ on the normal $r$-fold in CTX. Cut a curve $C$ in a very general proper positive-dimensional fibre, avoiding the singular locus and not contained in $\operatorname{Supp}B$. Check the dimension bound by shrinking the base for the singular locus, which has codimension at least two in $X$. Normalize $C$. Then $L\cdot C=0$ and $-K_X\cdot C\geq A\cdot C>0$. Apply bend-and-break on $X$ with $H=A+tL$ for $t>0$ to obtain

$$
H\cdot R\leq 2r\frac{H\cdot C}{-K_X\cdot C}\leq 2r .
$$

If the estimate is proved only for Cartier polarizations, approximate $H$ by rational ample ones and clear denominators. For fixed $t$, use a uniform bound on $A$-degree and a constant numerical class on a subsequence. There are only finitely many integral numerical classes with $A\cdot R\leq2r$ by the compact ample slice and Cartier lattice. For large $t$ the bound forces $L\cdot R=0$. This needs neither the compactified-fibre assertion nor the cone theorem being proved in §18. Using that cone theorem here would be circular.

## 4. Semiampleness and numerical torsion

### CT · Cascini–Tanaka, Lemmas 2.11 and 2.17

**Source proof.** Separate the following two local arguments from the global fibrewise theorem.

- [Lemma 2.11(3),(4)](https://arxiv.org/pdf/1706.04845v3#page=13), used at [9436–9447](bchm.tex#L9436), [9568](bchm.tex#L9568), [9609](bchm.tex#L9609) and [9817](bchm.tex#L9817), uses Stein factorization and the projection formula. With geometrically connected fibres the finite part is a universal homeomorphism. Kollár 1997, Proposition 6.6, gives factorization of a Frobenius power. Derive it in the finite case from [0CNF](https://stacks.math.columbia.edu/tag/0CNF), checking nilpotents and a uniform exponent. For normal target the source passes to finite covers and uses inseparable powers and Galois products. A shorter alternative is to choose a dominant integral component of the finite part and norm a section nonvanishing at the finitely many points over the given point. Check simultaneous avoidance over our infinite field. Stacks provides [0BD3](https://stacks.math.columbia.edu/tag/0BD3), [0BCY](https://stacks.math.columbia.edu/tag/0BCY) and [0BCZ](https://stacks.math.columbia.edu/tag/0BCZ).
- [Lemma 2.17](https://arxiv.org/pdf/1706.04845v3#page=16), used at [9921–9941](bchm.tex#L9921), is a vertical-divisor argument. Clear denominators and subtract a rational principal divisor to make the support vertical. Over each base prime subtract the largest ratio of coefficients to pullback multiplicities times its pullback. The new coefficients there are nonpositive and at least one is zero. Connectedness forces a negative component, if present, to meet a zero component over the generic point of the prime. Cut a curve on the latter meeting the negative locus. This contradicts relative nefness. The base prime must be $\mathbb Q$-Cartier and no prime upstairs may map to codimension at least two. Flattening supplies the second condition.

### CT · Theorem 1.2, including the correction

**Source proof.** The actual use is [line 9834](bchm.tex#L9834). [Lemma 6.1](https://arxiv.org/pdf/1706.04845v3#page=49) uses uncountability, cohomology and base change to go from closed fibres to all scheme points. The work of passing from all fibres to a relative system is Theorem 1.1. Its [three inductions](https://arxiv.org/pdf/1706.04845v3#page=3) are substantial.

| Implication | Further dependencies |
|---|---|
| $C_{n-1}\Rightarrow A_n$ (3.3, normal source and connected fibres) | Generic semiample contraction, birational modifications, vertical descent, relative Keel and the corrected generically numerically trivial case |
| $A_n\Rightarrow B_n$ (4.5, reduced and relatively numerically trivial) | Induction on the conductor and dimensions, gluing along the normalization via Ferrand pinching, control of line bundles and units, finite flat multisections. The Bhatt–Scholze route mentioned in Remark 1.3 is optional. |
| $A_n+B_n\Rightarrow C_n$ (5.6, connected fibres) | Bounded chains, finite equivalence relations and their geometric quotients in algebraic spaces (Kollár 2012, Theorem 6), positivity and descent on the quotient |

**Correction.** [Version 3, §8, Proposition 8.1](https://arxiv.org/pdf/1706.04845v3#page=51) replaces Proposition 3.2 because the authors found a gap in the proof of Theorem 2.30. Use the replacement. It introduces completion, a coefficient field by Cohen structure, approximation by a finite-type model and flattening. [Step 3](https://arxiv.org/pdf/1706.04845v3#page=53) applies de Jong’s alteration theorem 4.1 to the finite-type base model. A regular projective birational resolution would suffice there if its field and dimension hypotheses are met. The approximation can increase dimension. The manuscript explicitly specifies this revised proof.

**Proposed reduction using §20.** The reduced setting of [9406–9434](bchm.tex#L9406) is much more special. Test the following proof before implementing the three inductions.

1. Keep the closed-fibre argument from [9827–9834](bchm.tex#L9827), including lifting through nilpotents by Frobenius. Retain just the generic-fibre conclusion of CT Lemma 6.1. Alternatively descend the data to a countable field, embed its base function field into the uncountable ground field, and descend generation of a fixed multiple from the resulting closed fibre by flat base change.
2. Take the generic Stein contraction of $L$, so a multiple is pulled back from an ample bundle on the generic target. Take a projective model of that target over $U$, close the graph, flatten over the target by [081R](https://stacks.math.columbia.edu/tag/081R), resolve the modified target and normalize the dominating component as at [9921–9934](bchm.tex#L9921). Verify that $W\to X$ is birational, $g:W\to Y$ is Stein by the field of constants, and the fibre bound survives normalization.
3. Lemma 2.17 then gives $\mu^*L\sim_{\mathbb Q}g^*P$. Here $P$ is nef over $U$ by lifting curves. On the generic fibre over $U$ it is the pullback of an ample rational class by a birational map of targets, after retaining the morphism to the original target model. Verify the equality by the projection formula for the Stein map. Thus $P$ is big over $U$, also when the generic target is a point.
4. Move the [big quotient lemma, 9847–9869](bchm.tex#L9847) earlier. Its proof uses the [restriction proposition](bchm.tex#L9682), connected-fibre descent and the manuscript’s Keel argument. It can give relative semiampleness without invoking the positive-base corollary itself. Check this order when implementing the induction, including every use on a reduced support.

This proposal retains both descent lemmas and uses the already required flattening and resolution, with no claim to prove CT in general.

### Kle and CDL · Kleiman, Theorem 6.3, and Cossec–Dolgachev–Liedtke, Theorem 0.9.17

At [9874–9888](bchm.tex#L9874) the combined target is small to state. If rational curves span the numerical curve space of a normal projective variety over the uncountable algebraically closed field, every numerically trivial line bundle is torsion.

**Source proofs.**

- [Kleiman, Theorem 6.3, pp. 52–56](https://arxiv.org/pdf/math/0504020#page=52) needs only (b) $\Rightarrow$ (c) $\Rightarrow$ (a). Lemmas 6.5 and 6.6 give uniform section bounds, a common Euler polynomial and uniform regularity by induction and hyperplane sections. One fixed Quot scheme of finite type then parametrizes the line bundles. Two distinct powers in the same connected component have algebraically trivial ratio. The surface index argument in (h) $\Rightarrow$ (b) can be omitted for this implication.
- [Cossec–Dolgachev–Liedtke, §0.9, Theorem 0.9.17](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/EnriquesOne.pdf#page=166) uses Proposition 0.9.10 on the reduced neutral Picard scheme of a normal projective variety, Poincaré bundles, the dual abelian variety and biduality (Example 0.9.12). The numerical dimension formula involving the first Betti number is unnecessary. Constancy of maps from a projective line to the group is already addressed by [0AEN](https://stacks.math.columbia.edu/tag/0AEN).

**Proposed reduction to Picard schemes of curves.** This is attractive because the local Stacks tree has [0BA0](https://stacks.math.columbia.edu/tag/0BA0), including the representing group scheme, in [PicardOfCurveRegistered.lean](../../Stacks-main/StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardOfCurveRegistered.lean#L46), and [0BFA](https://stacks.math.columbia.edu/tag/0BFA) for projectivity of abelian varieties.

1. Given uniform vanishing and generation as in the proposed proof for Kee, fix a very ample $H$ and a common $m$ for $H^m L^n$ for all integers $n$. All $L^n$ are nef. For $j=m,\ldots,m+\dim X$, the Euler characteristic of $H^jL^n$ is its section dimension and is at most $h^0(H^{2j})$ by multiplication by a nonzero section of $H^jL^{-n}$. Interpolation leaves finitely many possible Hilbert polynomials. With a common number of generators, use finitely many Quot spaces ([0DPC](https://stacks.math.columbia.edu/tag/0DPC)) and the invertible locus. Pass to finite-type scheme charts. This suffices for the pigeonhole argument without equality of all the Hilbert polynomials.
2. Join the parameters for two powers in a connected family by a chain of integral curves, normalizing each to a smooth open curve $T$. For a family on $X\times T$, pull back to a smooth projective resolution $W\to X$. Extend to $W\times C$ for a smooth projective completion $C$ of $T$ by closing a divisor on this regular product.
3. After a fixed twist from $C$, the family gives $W\to\operatorname{Pic}^0(C)$. Along each closed fibre over $X$ the restrictions on $T$ coincide, so their classes on $C$ differ by a subgroup generated by the finitely many missing points. This gives only countably many possibilities. A connected proper image with only countably many closed points over the uncountable field is a point. The reduced image graph is therefore finite birational over normal $X$, so the map descends.
4. The descended map is constant on all rational curves. An ample bundle on the Jacobian therefore has numerically trivial pullback, forcing constancy on $X$. Use the rigidified Picard functor or see-saw on $W\times C$, then the projection formula for $W\to X$, to identify the two endpoint line bundles on $X$. Their ratio is a nonzero power of $L$.

This approach needs the family and descent arguments in steps 1–4. It would dispense with an Albanese duality theorem in arbitrary dimension.

## 5. Optional perturbation theorem

### TanP · Tanaka, Theorem 1

**Source proof.** [Tanaka, Propositions 2–3 and 8 and proof of Theorem 1](https://arxiv.org/pdf/1503.01264v4#page=14) uses strong F-regularity for klt and sharp F-purity for lc. The underlying inputs include the Frobenius trace and its behaviour in families (Lemmas 4–5 and CTX 2.6), Schwede’s F-adjunction for the lc argument, Schwede–Smith 3.9 for the F-regular argument, and Hara–Watanabe 3.3 to pass **from** F-singularities **to** discrepancy bounds. The converse and reduction modulo varying primes are unnecessary.

**Reduction using [§3.2](bchm.tex#L582).** The three uses are [9494–9506](bchm.tex#L9494), [10439–10446](bchm.tex#L10439) and [11967–11985](bchm.tex#L11967). On the chosen smooth model write the added class, doubled where requested, as a positive sum of free systems after clearing denominators. Divide the weight of each system among enough general members that every weight is at most $1/b$ for the simultaneous bound in §3.2. Then $v(D)\leq A_{M,R}(v)$ for the reduced snc support $R$, giving lc. With strict inequality in the weight bound, a klt boundary dominated by $R$ remains klt even where $A_{M,R}=0$, since there $v(D)=0$. Use rational weights for rational input. Averaging the doubled lc representative with the original dlt data preserves the old lc places, and one must descend the actual divisors using the principal relation. Once the free-system estimate and this descent are established, the general F-singularity perturbation theorem adds no separate prerequisite here.

## Recommended order of work

This table records priorities from the review of the published proofs. The [revised order](MINIMAL_DEPENDENCIES.md#coverage-and-order) includes a Frobenius substitute for the semigroup estimate and narrower targets in §§18, 20 and 22.

| Priority | What to verify first | Effect on scope |
|---|---|---|
| 1 | Surface residue duality and the two inclusions, followed by the finite subgroup argument and the small-morphism dimension lemma | Gives the coefficient formula and codimension-two isomorphism without the surface classification or a separate surface MMP |
| 2 | BB stabilization, the direct finite-Frobenius proof of Kee, and the free-system estimate of §3.2 | Supplies the trace argument, the CTX vanishing step, a boundedness argument for Kle, and the local TanP applications |
| 3 | In parallel, polynomial ultraproduct bounds and the complete-series semigroup estimate | Independent work required by §5 even with the accepted resolution theorem |
| 4 | Nef reduction, maximal-nef-dimension bigness, and quantitative bend-and-break, with TanI’s duality argument | The largest remaining independent group of results on the route to the cone theorem. Keep it independent of the same-dimensional MMP. |
| 5 | CT descent and the generic contraction argument, Picard schemes of curves, and the hyperplane estimate for Cut | Determines whether general fibrewise semiampleness, higher-dimensional Albanese duality and full continuity of real volume need to be implemented |

The dependencies above are for the proofs that supply the manuscript’s inputs. The [first audit’s uncited background](EXTERNAL_DEPENDENCIES.md#substantial-background-used-without-a-standalone-citation) remains necessary wherever it is used independently. A reduction only removes the indicated use.

