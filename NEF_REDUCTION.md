# Nef reduction for §§18 and 20

**Use the quotient the paper already constructs in §22.** Move [the proposition on curves of vanishing degree](bchm.tex#L11113) and [the numerical Hodge index test](bchm.tex#L11379) ahead of §18. Use the identity maps with polarizations $L+H/i$. The one additional geometric argument is to show that the projection from the graph to $X$ is quasi-finite along a whole general fibre of the other projection. That gives a proper morphism on an open by [Stacks 0BFP(4)](https://stacks.math.columbia.edu/tag/0BFP).

This is a proposed proof for this manuscript. It replaces the separate construction via maximal null subvarieties proposed in the [earlier audit](MINIMAL_DEPENDENCIES.md#one-family-for-both-ctx-uses). The argument below uses the statement of the internal quotient proposition as a lemma that the project must prove. **The extra cost of nef reduction is small to moderate after §22's shared work. The quotient itself remains substantial.**

[Exact targets](#the-two-uses) · [Proof](#proof-from-the-quotient-of-22) · [Lean inventory](#what-is-already-in-lean) · [Order of work](#proof-order-and-cost)

## The two uses

Work over an uncountable algebraically closed field $\Omega$ in positive characteristic, with everything initially defined over a countable algebraically closed subfield $k$. As in [§22](bchm.tex#L11100), a closed $\Omega$-point generic over $k$ represents the generic point of the $k$-model. We can enlarge $k$ by countably many data when choosing a new point. A curve through such a point may itself require further coefficients. The last clause of the quotient proposition is important for exactly this reason.

| Where | Input and sufficient conclusion |
|---|---|
| [§18, before the short-curve estimate](bchm.tex#L8833) | $X=G'$ is normal projective, $L$ is nef real Cartier, and a null curve exists through a point generic over $k$. Find **one** integral $L$-null curve entirely in $X_{\rm sm}$ and not contained in the prescribed boundary. Its normalization is the input to [quantitative bend-and-break](MINIMAL_DEPENDENCIES.md#the-remaining-bend-and-break-theorem). The preceding [point-jet and trace argument](MINIMAL_DEPENDENCIES.md#a-null-curve-from-jets-and-trace) is a separate proposed proof of existence of a null curve. |
| [§20, absolute case](bchm.tex#L9890) | $X$ is normal projective and $L$ is nef rational Cartier. Obtain a dominant rational map $X\dashrightarrow Y$ to a normal projective variety. Over a nonempty open $V$ of $Y$, the graph should identify with an open of $X$ proper over $V$, with $L$ numerically trivial on the fibres. Through a point generic over $k$, every integral $L$-null curve must be contracted. The paper can shrink and take Stein factorization. |

The property of the **whole** fibre matters. The positive-base case is applied to the open in the original $X$ at [9913–9919](bchm.tex#L9913). The [scheme fibre and its ideal](bchm.tex#L9965) and the [gluing argument](bchm.tex#L10172) also use properness. A rational map defined on a dense open need not give this. No uniqueness of a reduction map, theory of nef dimension, or assertion about all fibres of a compactified graph is needed.

For comparison, [Cascini–Tanaka–Xu, Theorem 2.9](https://arxiv.org/pdf/1305.3502v2#page=9) gives the proper open and very general curve criterion. The original [Bauer et al., Theorem 2.1 and Proposition 2.5](https://arxiv.org/pdf/math/0106147#page=2) use chains of curves and numerical propagation. [Witaszek, §§2.2–2.3](https://arxiv.org/pdf/1711.04380#page=9) treats the positive-characteristic construction via Chow families and quotients. The proof here gets the rational quotient from the manuscript and supplies properness directly.

## Proof from the quotient of §22

### 1. Specialize the sequence

Let $X$ be normal projective and $L$ nef real Cartier. Fix a very ample $H$. If no integral null curve passes through any point generic over $k$, use the identity. Otherwise one such curve supplies a covering family by taking the locus of its Hilbert point over $k$, exactly as at [11141–11150](bchm.tex#L11141). The evaluation dominates $X$ because its image contains a point generic over $k$. The geometric generic member has the same degree, as the chosen member is obtained from it by extension. In particular this argument starts from one curve and does not require a countable enumeration of all Hilbert polynomials here.

In [the proposition at 11113–11138](bchm.tex#L11113) take
$$
U=\operatorname{Spec}k,\qquad Z=Z_i=X,\qquad \phi_i=\operatorname{id},\qquad P_i=L+\frac1i H,\quad i\ge1 .
$$
These are ample real classes. On every fixed curve the degrees tend to its $L$-degree. We obtain $X\dashrightarrow Y$ with $\dim Y<\dim X$, $Y$ normal projective, and $k(Y)$ relatively algebraically closed in $k(X)$. The map is constant wherever defined on every $L$-null curve through a point generic over $k$. In particular it contracts the curves we will construct below even if their individual equations are outside $k$.

Let $\Gamma\subset X\times Y$ be the **reduced graph closure**, and let $p:\Gamma\to X$, $q:\Gamma\to Y$ be the projections. Both are projective and $p$ is birational. Write $h=\dim X-\dim Y$ and $N=p^*L$. Keeping the graph inside the product means that the fibre of $p$ over a closed point $z$ is a closed subscheme of $Y$. Normalizing the graph first is unnecessary.

### 2. Get numerically trivial fibres

Let $\widetilde F$ normalize the reduced geometric generic fibre of $q$. Its support is irreducible by the choice of $k(Y)$. In the quotient proposition all the maps on the graph now come from the morphism $p$. For a fixed ample $A$ on $\widetilde F$, the limiting assertion becomes
$$
0=\lim_i \left(N+\tfrac1i p^*H\right)\cdot A^{h-1}
  =N\cdot A^{h-1}
$$
on that normalization, with pullbacks understood. This also follows by applying the proposition on the normalized graph and descending to the reduced graph. Nefness implies numerical triviality. For any given curve, take successive sufficiently ample cuts containing the curve and meeting properly. The resulting effective cycle contains the curve with positive multiplicity and has zero total degree against the nef class. This is the argument at [9904–9912](bchm.tex#L9904). Descend through the finite normalization by lifting curves. If $Y$ is a point this says $L\equiv0$ and the constant map works.

Shrink to an open $Y_0$ where $q$ is flat of relative dimension $h$ with geometrically irreducible fibre supports. The mixed degree of $N$ against a fixed relatively very ample class to power $h-1$ is constant there by flatness. At the generic fibre it is zero, also on the scheme fibre since multiplicities just weight the component degrees. Hence $N$ is numerically trivial on the fibres over $Y_0$ by the same curve test. All these steps allow nonreduced fibres. Relative algebraic closure of function fields does not guarantee geometric reducedness in this characteristic.

### 3. Rule out a base point on a general fibre

Choose $x$ generic over $k$ in the isomorphism open of $p$, and put $w=p^{-1}(x)$, $t=q(w)$. Use $\Omega$-points throughout this step. Then $t$ is generic over $k$ on $Y$, in particular $t\in Y_0$.

Suppose that $p$ fails to be quasi-finite at a closed point $(z,t)$ of $\Gamma_t$. There is an integral projective curve $B$ through $t$ in $p^{-1}(z)\subset Y$. Thus the same point $z$ is in the members over all of $B$.

Take the reduced closure $T$ in $\Gamma$ of $q^{-1}(B\cap Y_0)$. It is integral of dimension $h+1$. Indeed this inverse image maps openly onto the integral curve by flatness and finite presentation and has irreducible generic fibre. Hence it is irreducible. Taking the closure preserves both the **entire** fibre over $t$ and the section $S=\{z\}\times B$. In particular $w\in T$. We will show $N|_T\equiv0$.

**Numerical calculation.** Write $G$ for the pullback to $T$ of a smooth closed point of $B\cap Y_0$ and $A$ for any very ample divisor on $T$. Use the bilinear form
$$Q(D,E)=D\cdot E\cdot A^{h-1}.$$
The numerical test in [§22, lines 11379–11402](bchm.tex#L11379) says that $Q$ is negative definite on the perpendicular of $A$ in the space of numerical Cartier classes. We have
$$
Q(G,A)>0,\quad Q(G,G)=Q(N,G)=0,\quad Q(N,N)\ge0.
$$
Indeed $G$ is a nonzero fibre divisor with trivial restriction to itself, and $N$ is nef and numerically trivial on it. Put $c=Q(N,A)/Q(G,A)$. Then $N-cG$ is perpendicular to $A$ and has nonnegative square. So $N\equiv cG$. But $N\cdot S=0$ because $p$ contracts $S$, and $G\cdot S=1$. Thus $c=0$. This is the higher-dimensional form of the surface calculation in [Bauer et al., Proposition 2.5](https://arxiv.org/pdf/math/0106147#page=3).

**Contradiction.** Cut an integral curve $D\subset T$ through $w$ dominating $B$, using precisely the multisection construction at [9948–9954](bchm.tex#L9948). Namely cut by $h$ sufficiently ample divisors through $w$ so their intersection with the fibre is zero dimensional there. There is a curve component through $w$ and it cannot be vertical. As $p$ is an isomorphism near $w$, its image $p(D)$ is a curve through $x$. It is $L$-null by the projection formula, and the rational map varies along it because $q(D)=B$. This contradicts the last clause of the quotient proposition.

### 4. Obtain a proper morphism on an open

Let $O\subseteq X$ be the largest open over which $p$ is an isomorphism. By [Stacks 0BFP(4)](https://stacks.math.columbia.edu/tag/0BFP), every closed point of $\Gamma_t$ maps into $O$, using normality of $X$. The whole fibre therefore maps there, since otherwise its closed complement would contain a closed point. Set
$$V=Y_0\setminus q\bigl(\Gamma\setminus p^{-1}(O)\bigr).$$
Properness of $q$ makes this an open neighbourhood of $t$. Now $p$ identifies $q^{-1}(V)$ with an open $X^\circ$ of $X$, and $X^\circ\to V$ is projective. The fibre through a chosen point is closed in $X$ by properness, so a curve contracted on its domain lies in that fibre if it passes through that point. This proves exactly the extra properness assertion. The field-theoretic and purely inseparable steps are confined to the existing §22 proposition.

### 5. Specialize to each use

**§18.** In the nontrivial case $h>0$, work on the proper open just obtained. After shrinking the base, the intersection of a fibre with the singular locus of $X$ has dimension at most $h-2$. Indeed normality gives codimension at least two upstairs. Discard the images of the nondominant components and apply the fibre dimension bound to the others. Take $x$ outside the prescribed boundary, generic over a countable field containing the data. Enlarging the field used to choose this point preserves genericity over the original field. If $h=1$ take the reduced fibre. Otherwise cut it by $h-1$ general high ample divisors through $x$, avoiding the singular locus in the final intersection. An integral curve component through $x$ has all the required properties. Its normalization maps to the smooth locus.

**§20.** Restrict to the proper open before applying the positive-base theorem and the generic descent argument. Normalization and Stein factorization in [9896–9941](bchm.tex#L9896) preserve the required open after shrinking. There is also a shortcut at [9943–9954](bchm.tex#L9943). After the modifications and $\mu^*L\sim_{\mathbb Q}g^*P$, take one $x$ generic over a field containing all the data, identifying the good open with its preimage in $W$. Put $y=g(x)$. If a $P$-null curve goes through $y$, flatness and the same multisection construction give a curve through $x$ dominating it. Its image on $X$ is $L$-null, contradicting the quotient property. This supplies the single point needed for [the fibre estimate](bchm.tex#L9965), and gives positive degree if the base is a curve. A second countability argument on a Hilbert scheme of curves on $Y$ can be omitted.

## What is already in Lean

The useful split is between the scheme arguments for the two projections of the graph and the numerical and family arguments that make the graph useful.

| Operation | Available in Axiom Stacks | Work in this application |
|---|---|---|
| Shrink the base | [Generic flatness and finite presentation](Stacks/StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/GenericFlatness.lean#L1269), [function-field criterion](Stacks/StacksFrontier/AlgebraicGeometry/Variety/GeometricIrreducibleComponents/FunctionField.lean#L278), [geometric irreducibility after shrinking](Stacks/StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GenericResidueField.lean#L336) | Apply to the graph, track extension of fields and use reduced supports. |
| Restrict over a test curve | [Open map and irreducible generic fibre](Stacks/StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/IntegralSource.lean#L83), [generic dimension](Stacks/StacksFrontier/AlgebraicGeometry/Variety/FibreDimension.lean#L265), [dimension over a codimension-one point](Stacks/StacksFrontier/AlgebraicGeometry/Variety/FibreDimension.lean#L621) | Apply after base change, take the reduced closure with its section and construct the prescribed multisection. |
| Get the proper open | [Zero local fibre dimension](Stacks/StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/QuasiFinite.lean#L65), [quasi-finite locus](Stacks/StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/Locus.lean#L66), [normal birational isomorphism locus](Stacks/StacksFrontier/AlgebraicGeometry/Variety/Geometric/BirationalIsomorphismLocus.lean#L726) | Prove the dimension bound on the single closed fibre in step 3. Properness and the isomorphism locus then give step 4. |

I checked the nine linked declarations in the table with `lake env lean` using Lean 4.37.0-rc1. Each reported only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.

The following additional results were inspected in the source. They address significant parts of the remaining constructions.

* A [proper representing scheme for a fixed Hilbert polynomial](Stacks/StacksFrontier/AlgebraicGeometry/Quot/ProjectiveQuot/SchemeRepresentation.lean#L90) is available, taking rank one for subschemes of projective space. The declaration asserts properness. There are also a [universal family](Stacks/StacksFrontier/AlgebraicGeometry/Quot/PolarizedHilbertUniversalFamily.lean#L120) and a [base change comparison](Stacks/StacksFrontier/AlgebraicGeometry/Quot/ProjectiveQuotClosedSubschemeBaseChange.lean#L251). Passing to the locus of a curve defined over an extension field, proving domination and organizing §22's families still require work.
* [Constancy of Euler sums](Stacks/StacksFrontier/AlgebraicGeometry/Perfect/InvertibleFibreEulerConstant.lean#L81) applies to invertible sheaves in proper flat families locally of finite presentation over a preconnected base. [Intersection numbers as alternating sums](Stacks/StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersection.lean#L236), [component multiplicities](Stacks/StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/Components.lean#L118), [restriction to Cartier divisors](Stacks/StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/DivisorIntersectionProper.lean#L142) and [degrees under pullback](Stacks/StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/Pullback.lean#L698) cover much of the intersection theory. One still needs to compare the two Euler characteristic interfaces, assemble mixed degree constancy and extend multilinearly to real divisors.
* [Bertini irreducibility](Stacks/StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniUniversalDivisorGenericFibre.lean#L335) is useful for the index argument in §22. The prescribed base locus, reduction to a surface, index inequality and numerical equality case are further steps. I did not locate a ready-to-apply numerical Hodge index theorem, a nef reduction theorem, or the quotient of §22 in the inspected sources.

## Proof order and cost

1. Move the geometric quotient in [§22](bchm.tex#L11100) and the [index test](bchm.tex#L11379) before §18. These arguments can use the shared foundations without assuming the same-dimensional cone theorem, base point freeness or nonvanishing. The auxiliary incidence varieties can exceed the dimension bound, so it matters that the resolution step here is on surfaces.
2. Specialize the quotient to the identity sequence, prove numerical triviality and do the one-curve test for the graph. The extra work is **small to moderate conditional on those shared results**. The difficult new check is that no indeterminacy point lies on the whole general fibre.
3. Apply the two specializations above. The **substantial** part still to be developed is the shared quotient and numerical geometry. A separate formalization of the full chain quotient in the original sources would duplicate much of that effort.

The [Lean statement of the BCHM Theorem 1.2 analogue](Main.lean#L225) has no nef reduction hypothesis. The reduction described here is a proposed mathematical argument, with no claim of a complete Lean proof.

