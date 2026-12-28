# The trusted base

Lean's kernel checks proofs.  It does not check what a statement means: that rests on the definitions the
statement uses.  This page counts them and says where each was read against the mathematics.

## The whole library

The roots are the 1 500 labelled theorems of the three tiers and the 923 statements of `Preprints/`.  They depend
on these constants:

| Constants | all | read in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | read in `INTERIOR.md` | unread | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 1 739 | | | | |
| AxiomMath's, named by the library | 825 | 609 | 216 | 0 | 192 |
| AxiomMath's, behind those | 2 848 | 191 | 2 657 | 0 | 183 |

- **AxiomMath's.**  All 3 673 are read, in [`AXIOMMATH_MAP.md`](../../results/AXIOMMATH_MAP.md),
  [`AXIOMMATH_TAGS.md`](../../results/AXIOMMATH_TAGS.md) or [`INTERIOR.md`](INTERIOR.md).  None says something
  other than its source; where one omits a hypothesis or restricts a universe, its row says so.  All but one
  (`CategoryTheory.Filtration.ofAntitone`) are in `StacksFrontier`, which is written by AI and which AxiomMath has
  not reviewed.  None is
  an axiom; 5 are opaque.
- **The library's.**  737 are in the `Defs.lean` files, 1 002 in other modules.  The statements of `Preprints/`
  alone need at most 827 definitions, 716 of them in `Defs.lean` files.
- **The derived tensor product.**  Three structures in `INTERIOR.md` hold a derived functor with its comparison
  map and shifts.  Such a datum is unique up to a unique compatible isomorphism, and the library uses only the
  canonical one.
- **A citation.**  AxiomMath's files in `Homology/KFlat/` cite Stacks 079U for the shifts of a bifunctor; 079U
  is the compatibility of $Lf^*$ with $\otimes^{\mathbf L}$.  The sign $(-1)^{pq}$ is that of 0FNG.

## The first two tiers

The roots are 356 labelled theorems and 185 statements of `Preprints/`.

| Constants | all | read in `AXIOMMATH_MAP.md` or `AXIOMMATH_TAGS.md` | read in `INTERIOR.md` | unread | with a Stacks tag |
|---|---|---|---|---|---|
| the library's | 514 | | | | |
| AxiomMath's, named by the library | 104 | 93 | 11 | 0 | 34 |
| AxiomMath's, behind those | 489 | 76 | 413 | 0 | 64 |

## Definitions of the library

These are read against [Lan26m], where a row names no other source.  Each is the notion of the source.

| Definition | Meaning | Source |
|---|---|---|
| `FourierMukai.DirectImageLocalization.IsStructureUnitIso` | $\mathcal{O}_X \to \mathbf{R}f_*\mathcal{O}_Y$ is an isomorphism | Definition 2.7 |
| `FourierMukai.DirectImageLocalization.supportedKernel`, `FourierMukai.DirectImageLocalization.SupportedQuotient`, `FourierMukai.DirectImageLocalization.toSupportedQuotient` | the objects of $D^b_{\operatorname{coh}, \lvert f\rvert^{-1}(T)}(Y)$ with $\mathbf{R}f_*B \cong 0$, the Verdier quotient by them and the quotient functor | Definition 2.12 (1) |
| `FourierMukai.DirectImageLocalization.quotientPush` | $\Phi^T_f$: the functor on this quotient which $\mathbf{R}f_*$ induces | Definition 2.12 (2) |
| `FourierMukai.DirectImageLocalization.baseChangeSystem` | the system of the $Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(R_j)$ with vertex $Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(R_\infty)$ | Lemma 2.15 |
| `DerivedCategory.Koszul.obj`, `DerivedCategory.Koszul.ι`, `DerivedCategory.Koszul.π` | $K(x_1) \otimes^{\mathbf{L}} \cdots \otimes^{\mathbf{L}} K(x_q)$ for the cones $K(x_i)$ of $x_i$ on $R$; the map from $R$; the map to $R$ from the product of the $K(x_i)[-1]$ | Lemma 2.16 |
| `CategoryTheory.ObjectProperty.IsRetractDense`, `CategoryTheory.Functor.HasRetractDenseImage` | every object is a retract of an object with the property, in a triangulated category the same as a direct summand; the essential image of a functor has this property | Definition 3.2 |
| `FourierMukai.AlgebraicSpace.eulerChar`, `FourierMukai.AlgebraicSpace.eulerIndex` | $\chi(P, \mathcal{F})$ for $P$ over a field; the index in $\mathbb{Z}$ of the subgroup which the $\chi(P, \mathcal{F})$, $\mathcal{F}$ coherent, generate, which is its nonnegative generator | Definition 3.7 |
| `FourierMukai.AlgebraicSpace.HasFibreIndexOne` | $d(Y \times_X \operatorname{Spec}\kappa(x)) = 1$, for a monomorphism $\operatorname{Spec}\kappa(x) \to X$ which represents $x$ | Theorem 3.11 (2) |
| `FourierMukai.DirectImageLocalization.HasFullyFaithfulDirectImages`, `FourierMukai.DirectImageLocalization.HasEquivalenceDirectImages` | for every regular $Y$ proper over $\operatorname{Spec}(A)$ with $\mathcal{O} \cong \mathbf{R}g_*\mathcal{O}_Y$ and every closed point $x$ the functor $\Phi^x_g$ is fully faithful, or an equivalence; $\operatorname{Spec}(A)$ and $Y$ are those of the site | Definition 5.7 |
| `FourierMukai.DirectImageLocalization.IsAcyclicChain` | quasi-coherent ideals $\mathcal{O}_Y = I_0 \supseteq I_1 \supseteq \cdots$, $I_1 \neq \mathcal{O}_Y$, with $\mathfrak{m}I_j \subseteq I_{j+1}$, $H^i(Y, I_j) = 0$ for $i > 0$ and $j \geq 1$, and some $I_j \subseteq \mathfrak{m}^b\mathcal{O}_Y$ for every $b \geq 1$ | Definition 7.3 |
| `FourierMukai.AlgebraicSpace.IsBirationalHom` | $f$ is an isomorphism over an open subspace $U$ of $X$ which is dense and has a dense inverse image | Definition 8.2 |
| `AlgebraicGeometry.divisorFunctions` | on an integral scheme: the sections of $\mathcal{O}_X(D)$ over $U \neq \emptyset$ as a submodule of the function field | Definition 9.2 (1) |
| `AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal` | every point has an open neighbourhood $U$ with $D\vert_U = \operatorname{div}(\psi)$ | Definition 9.2 (2) |
| `AlgebraicGeometry.RationalSection.properShriek` | the rational section of $h^!\omega$ which the trace maps to $s$, for $h$ proper and birational | Definition 9.9 (1) |
| `AlgebraicGeometry.Scheme.normalizationIn`, `AlgebraicGeometry.Scheme.fromNormalizationIn` | the normalization $V$ of $W$ in $L$, and $g \colon V \to W$ | Setup 9.15 |
| `AlgebraicGeometry.IsMaximallyDominating` | generic points of irreducible components are mapped to such points | Definition 9.21 |
| `FourierMukai.DirectImageLocalization.FibreDimensionLE` | every fibre $Y \times_X \operatorname{Spec}\kappa(x)$ is empty or has dimension at most $e$ | Lemma A.2 |
| `FourierMukai.Toric.IsRationalCone`, `FourierMukai.Toric.IsFan`, `FourierMukai.Toric.IsRefinement` | a cone generated by finitely many lattice points which contains no line; a finite set of these which contains the faces of its cones and whose cones meet in faces; every cone lies in one of the fan, with the same union | Reminder B.1 |
| `FourierMukai.Toric.toricScheme` | the schemes $\operatorname{Spec} R[S_\sigma]$, glued along the inclusions of cones; the source has $R = \mathbb{Z}$ | Reminder B.1 |
| `FourierMukai.Toric.cutFan` | $\Delta_u$: the cones $\sigma \cap H_u^s$ with $\sigma \in \Delta$ and $s \in \{+, -, 0\}$ | Lemma B.3 |
| `AlgebraicGeometry.crepantDivisor` | $B = h^*(K_W + \Delta) - K_Y$, with $K_Y$ defined by the same rational section as $K_W$ | Lemma 9.13 (3) |
| `KummerAlgebra` | the ring $B[t_i]/(t_i^w - a_i)$; the unit $u$ and the $z_j$ of the source are the $a_i$ | Lemma 9.20 |
| `KummerAlgebra.root` | the class of $t_i$ | Lemma 9.20 |
| `IsPartOfRegularParametersAt` | the $a_i$ in the prime $p$ are linearly independent in the cotangent space of $B_p$; for $B_p$ regular: they form part of a regular system of parameters | Lemma 9.20 |
| `AlgebraicGeometry.kummerCover` | the morphism from the spectrum of the Kummer algebra to $\operatorname{Spec}(B)$ | Lemma 9.20 |
| `AlgebraicGeometry.Scheme.Hom.ramificationIndex` | the largest $e$ such that $\mathfrak{m}_{g(x)}$ maps into $\mathfrak{m}_x^e$; at a prime divisor over a prime divisor: the order of a uniformizer | Lemma 9.16 (2) |
| `AlgebraicGeometry.HasStrictNormalCrossingsSupport` | the reduced closed subscheme on the closed subset is a strict normal crossings divisor or empty | Definition 9.3; Stacks, Tag 0BI9 |
| `AlgebraicGeometry.pullbackStalkMap` | the canonical map $H^m(\omega)_{p(y)} \to H^m(\mathbf{L}p^*\omega)_y$ | Stacks, Tag 0098 |
| `AlgebraicGeometry.RationalSection.pullback` | at a generic point $\eta$: the image of $s_{p(\eta)}$ under this map, in the same degree | Lemma 9.31 |
| `AlgebraicGeometry.AlgebraicCycle.regularPullback` | the coefficient at $x$ is that of $D$ at $p(x)$ if both points have codimension one, else $0$ | Definition 9.28 |
| `AdjoinRoot.unitRoot` | the class of $t$ as a unit of $L = K[t]/(t^w - x)$, for $x \neq 0$ and $w \neq 0$ | Lemma 9.36 |
| `AdjoinRoot.cyclicModule` | $t^a C$ for an integer $a$, with $C$ the integral closure of $B$ in $L$ | Lemma 9.36 |
| `AlgebraicGeometry.Scheme.genericFunctionsEquiv` | on an integral scheme: a rational function is an element of the function field, its value at the generic point | Definition 9.2 (1) |
| `FourierMukai.DirectImageLocalization.quotientPushTop` | $\Phi_f = \Phi_f^{\lvert X\rvert}$, the functor on the Verdier quotient without a condition on the support | Definition 2.12 (2) |
| `FourierMukai.IntegralTransform.structureQcObj` | $\mathcal{O}_X$ in degree $0$, as an object of $D_{\operatorname{qc}}(X)$: the object is that of $D(\mathcal{O}_X)$, and the second part is a proof that its cohomology is quasi-coherent | [GL26, Lemma 5.3] |
| `FourierMukai.DirectImageLocalization.specQuotientHom` | the closed immersion $\operatorname{Spec}(A/J) \to \operatorname{Spec}(A)$ for an ideal $J$ of $A$ | Lemma 6.4 |
| `FourierMukai.DirectImageLocalization.baseIdealSheaf` | $J\mathcal{O}_W$ for $q \colon W \to \operatorname{Spec}(A)$: the submodule of $\mathcal{O}_W$ generated by the local sections $as$ with $a \in J$ | Section 2.1, ideals of the base |
| `AlgebraicGeometry.Scheme.Hom.isoOpen` | $U_h$: the union of the open subsets of $W$ over which $h$ is an isomorphism, which is the largest one | Definition 9.4 (1) |
| `AlgebraicGeometry.Scheme.Hom.exceptionalLocus` | $\operatorname{Exc}(h) = Y \setminus h^{-1}(U_h)$ | Definition 9.4 (1) |
| `AlgebraicGeometry.Scheme.Hom.IsExceptionalPoint` | the point has codimension one and lies in $\operatorname{Exc}(h)$: it is the generic point of an exceptional prime divisor | Lemma 9.6 |
| `AlgebraicGeometry.IsPair` | $\Delta$ is an effective $\mathbb{Q}$-divisor and $K_W + \Delta$ is $\mathbb{Q}$-Cartier, for one choice of the dualizing complex and the rational section | Definition 9.9 (2) |
| `AlgebraicGeometry.IsCanonicalPair` | a pair whose coefficients are at most one and whose discrepancies at the exceptional prime divisors are nonnegative | Definition 9.9 (5) |
| `AlgebraicGeometry.IsExcellentOverRat` | the scheme is excellent and has a morphism to $\operatorname{Spec}(\mathbb{Q})$ | Definition 9.9 |
| `AlgebraicGeometry.IsKltType` | the scheme is excellent, over $\mathbb{Q}$, and carries a klt pair | Definition 9.9 (6) |
| `AlgebraicGeometry.IsRatCartier` | for some $n > 0$ every point has an open neighbourhood $U$ with $nD\vert_U = \operatorname{div}(\psi)$ for a rational function $\psi$ which is nonzero on every component | Definition 9.2 (2) |
| `AlgebraicGeometry.ratCartierPullback` | $h^*D$ for a $\mathbb{Q}$-Cartier divisor $D$ and a morphism $h$ which maps generic points to generic points: the only divisor with $nh^*D = \operatorname{div}(h^*\psi)$ on $h^{-1}(U)$ whenever $nD\vert_U = \operatorname{div}(\psi)$ | Definition 9.2 (2) |
| `AlgebraicGeometry.divisorSheaf` | $\mathcal{O}_W(D)$: the rational functions $f$ on $U$ with $\operatorname{div}(f) + D \geq 0$ on the components of $U$ on which $f \neq 0$ | Definition 9.2 (1) |
| `AlgebraicGeometry.relativeCurveDegree` | $\frac{1}{r}\deg(\mathcal{O}_Y(rD)\vert_C)$ for a closed subscheme $C$ of dimension at most one of a fibre of a proper morphism | Definition 10.5; Stacks, Tag 0AYR |
| `AlgebraicGeometry.IsRelativelyNef` | $D$ is $\mathbb{Q}$-Cartier and has nonnegative degree on every integral closed subscheme of dimension one of a fibre of $h$, for every $r > 0$ with $rD$ Cartier | Definition 9.4 (2) |
| `AlgebraicGeometry.Scheme.Hom.IsGenericallyFinite` | the morphism maps generic points to generic points and is finite over a dense open subset of the target | Definition 9.4 (2) |
| `AlgebraicGeometry.IsBigOverField` | the sections of $L$ over a scheme $X$ over a field, which form a space of finite positive dimension, generate $L$ on a dense open subset $U$, and the morphism from $U$ to projective space which a basis defines is generically finite onto its scheme-theoretic image | Definition 9.4 (2) |
| `AlgebraicGeometry.IsRelativelyBigModule` | for one $n > 0$ the restriction of $L^{\otimes n}$ to the fibre over every generic point of the target is big in this sense, if the fibre is not empty | Definition 9.4 (2) |
| `AlgebraicGeometry.IsRelativelyBig` | $\mathcal{O}_Y(rD)$ is $h$-big in this sense for some $r > 0$ with $rD$ Cartier | Definition 9.4 (2) |
| `AlgebraicGeometry.RationalSection` | at every generic point $\eta$ an integer $m$ and a nonzero element of $H^m(\omega)_\eta$ | Definition 9.9 (1) |
| `AlgebraicGeometry.RationalSection.divisor` | the canonical divisor of $\omega$ and $s$: the coefficient at a prime divisor is the $n$ with $s = \pi^n g$, for a generator $g$ of the stalk and a uniformizer $\pi$ | Definition 9.9 (1) |
| `AlgebraicGeometry.canonicalDivisor` | $K_Y$ for $h \colon Y \to W$ proper and birational: the canonical divisor of $h^!\omega$ and of the rational section which the trace maps to $s$ | Definition 9.9 (1) |
| `AlgebraicGeometry.logCanonicalDivisor` | $K_W + \Delta$, with $K_W$ the canonical divisor of $\omega$ and $s$ | Definition 9.9 (2) |
| `AlgebraicGeometry.discrepancy` | $a(F, W, \Delta)$: the coefficient of $K_Y - h^*(K_W + \Delta)$ at the generic point of $F$ | Definition 9.9 (4) |
| `AlgebraicGeometry.IsLogResolution` | $h$ is projective and birational, $Y$ is regular, $\operatorname{Exc}(h)$ has pure codimension one or is empty, and its union with the strict transform of the support of the divisor has strict normal crossings support | Definition 9.9 (3) |
| `AlgebraicGeometry.IsKltPair` | $\Delta$ is an effective $\mathbb{Q}$-divisor, $K_W + \Delta$ is $\mathbb{Q}$-Cartier, and the discrepancy is greater than $-1$ at every prime divisor of every normal scheme proper and birational over $W$, for one choice of the dualizing complex and the rational section | Definition 9.9 (5) |
| `AlgebraicGeometry.principalCycle` | $\operatorname{div}(f)$: the coefficient at a prime divisor $P$ is $\operatorname{ord}_P(f)$, and zero on the components on which $f = 0$ | Definition 9.2 (1) |
| `AlgebraicGeometry.AlgebraicCycle.roundUp` | $\lceil D \rceil$, coefficientwise | Definition 9.2 (1) |
| `AlgebraicGeometry.AlgebraicCycle.closedSupport` | the closure of the set of points with nonzero coefficient | Definition 9.2 (1) |
| `AlgebraicGeometry.divisorIdeal` | $\mathcal{O}_W(D)$ for $D \leq 0$ as an ideal sheaf: the functions which lie in $\mathfrak{m}_x^{-D(x)}$ at every point $x$ of codimension one | Definition 9.2 (1) |
| `AlgebraicGeometry.strictTransform` | the generic point of $h^{-1}_*P$: the only point over the generic point of $P$ | Lemma 9.6 |
| `AlgebraicGeometry.strictTransformCycle` | $h^{-1}_*D$: the coefficient at $y$ is that of $D$ at $h(y)$ if $h(y) \in U_h$, else $0$ | Definition 9.9 (4) |
| `AlgebraicGeometry.IsRatAmple` | $\mathcal{O}_V(rD)$ is ample for some $r > 0$ with $rD$ Cartier | Definition 10.5 |
| `AlgebraicGeometry.IsRatLinearlyEquivalent` | $r(D - D') = \operatorname{div}(f)$ for some $r > 0$ and a rational function $f$ which is nonzero on every component | Definition 10.5 |
| `AlgebraicGeometry.NormalModel` | the normal integral schemes with a proper birational morphism $\rho$ to $X$, with the morphisms over $X$ | Definition 10.3 |
| `AlgebraicGeometry.NormalModel.center` | the closure of the image $\rho(y)$ of the generic point $y$ of the prime divisor | Definition 10.7 |
| `AlgebraicGeometry.NormalModel.IsExceptionalOverBase` | $y$ has codimension one in the model and $\rho(y)$ has codimension at least two in $X$ | Definition 10.7 |
| `AlgebraicGeometry.NormalModel.IsBirationalTransform` | $y$ and $y'$ have codimension one and their local rings are the same subring of the function field of $X$ | Definition 10.7 |
| `AlgebraicGeometry.NormalModel.birationalTransform` | the coefficient at $y'$ is that of $B$ at the point $y$ of which $y'$ is the birational transform, and $0$ if there is none | Definition 10.7 |
| `AlgebraicGeometry.NormalModel.discrepancy` | $a(F, V, B)$: the coefficient of $K_{V''} - p^*(K_V + B)$ at the strict transform of $F$, the same for every model $V''$ over $V$ and the model of $F$ | Lemma 10.9 (3) |
| `AlgebraicGeometry.finitePullback` | for a finite morphism $g$: the coefficient of $g^*D$ at $x$ is the ramification index of $g$ at $x$ times the coefficient of $D$ at $g(x)$ | Lemma 9.16 (2) |
| `AlgebraicGeometry.ramificationDivisor` | $\sum_{P'}(r_{P'} - 1)P'$ over the prime divisors of the source | Lemma 9.16 (3) |
| `AlgebraicGeometry.finiteBoundary` | $\Delta_V = g^*\Delta - \sum_{P'}(r_{P'} - 1)P'$ | Proposition 9.18 |
| `AlgebraicGeometry.Scheme.Hom.functionFieldPullback` | $K \to L$ for the function field $K$ of $W$ and the ring $L$ of rational functions on $V$: at each generic point $\zeta$ of $V$ the map of local rings $K = \mathcal{O}_{W,g(\zeta)} \to \mathcal{O}_{V,\zeta}$ | Setup 9.15 |
| `AlgebraicGeometry.pushforwardStalkMap` | the canonical map $H^m(\mathbf{R}g_*M)_{g(y)} \to H^m(M)_y$ | Definition 9.9 (1) |
| `AlgebraicGeometry.IsTraceFamily` | for $g$ finite: the element $t = (t_\zeta)$ of the product of the generic stalks of $H^m(g^!\omega)$ corresponds to the $K$-linear map $\varphi \colon L \to H^m(\omega)_\eta$, $\varphi(l) = \operatorname{Tr}_g(lt)$, with $\operatorname{Tr}_g$ the trace $\mathbf{R}g_*g^!\omega \to \omega$ on the stalk at $\eta$ | Lemma 9.16 (3) |
| `AlgebraicGeometry.IsFieldTraceSection` | the rational section of $g^!\omega$ in the degree of $s$ which corresponds to $l \mapsto \operatorname{Tr}_{L/K}(l)s$, that is $\operatorname{Tr}_{L/K} \otimes s$ | Lemma 9.16 (3) |
| `FourierMukai.Toric.toricScheme.map` | the morphism $X_{\Delta'} \to X_\Delta$ of a refinement: the unique one which on every $U_\tau$ is $U_\tau \to U_\sigma \to X_\Delta$ for $\tau \subseteq \sigma$ | Lemma B.5 (1) |
| `FourierMukai.Toric.toricObject`, `FourierMukai.Toric.toricSpace` | $X_\Delta \times_{\operatorname{Spec}(R)} S$ over the base scheme $S$, as an object of the site and as an algebraic space; the source has $R = \mathbb{Z}$ | Reminder B.1 |
| `FourierMukai.Toric.toricObjectMap`, `FourierMukai.Toric.toricSpaceMap` | the base change to $S$ of the morphism of a refinement, in the site and as a morphism of algebraic spaces | Lemma B.6 |
| `FourierMukai.Toric.toricProduct` | $(X_\Delta \times_{\operatorname{Spec}(R)} S) \times_S X = X_\Delta \times_{\operatorname{Spec}(R)} X$ | Reminder B.1 |
| `FourierMukai.Toric.toricProductMap` | $f \times \operatorname{id}_X$ for the morphism $f$ of a refinement | Lemma B.6 and Theorem B.8 |

These definitions of AxiomMath are named by the statements on Section 6.

| Definition | Meaning |
|---|---|
| `AlgebraicGeometry.Space.globalFunctionsOfMap` | the ring map $\Gamma(T, \mathcal{O}_T) \to \Gamma(X, \mathcal{O}_X)$ of $f \colon X \to T$: on every étale chart the pullback of functions |
| `AlgebraicGeometry.Space.specQuotientOverSite` | $\operatorname{Spec}(A/I)$ for an ideal $I$ of $A = \Gamma(V, \mathcal{O}_V)$, over the base through $V$ |
| `AlgebraicGeometry.Space.specQuotientSiteHom` | the closed immersion $\operatorname{Spec}(A/I) \to V$ |
| `AlgebraicGeometry.Space.ringHomIdealSheaf` | $I\mathcal{O}_X$ for a ring map $A \to \Gamma(X, \mathcal{O}_X)$: the image of the multiplication by the elements of $I$ on $\mathcal{O}_X$ |
| `AlgebraicGeometry.Space.kernelIdealSheaf` | the kernel of $\mathcal{O}_Y \to f_*\mathcal{O}_X$ as a submodule of $\mathcal{O}_Y$ |

## Lists and method

- [`trusted-base-full.tsv`](trusted-base-full.tsv) lists the constants of the whole library,
  [`trusted-base.tsv`](trusted-base.tsv) those of the first two tiers: module, kind, place, name, Stacks tags and
  review.
- [`TrustedBase.lean`](TrustedBase.lean) computes them, at AxiomMath `f56a316` with the corrections of
  `results/AXIOMMATH_EDITS.md`; its docstring gives the method.
- The lists may hold a constant on which no meaning depends, since proofs inside definitions are followed too.
  They miss none of the library's or AxiomMath's.
- A constant counts as read only if a table row names it.
