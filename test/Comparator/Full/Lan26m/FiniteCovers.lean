/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Supported.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldSpaceRingHom.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicChain.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Limits.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ZariskiSite.Defs
import Preliminaries.Categories.ObjectProperty.RetractDense.Defs
import Preliminaries.Fields.KummerExtension.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CrepantDivisor.Defs
import SchemeTheory.Divisors.DivisorFunctions.Defs
import SchemeTheory.Divisors.DivisorIdeal.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Hurwitz.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Defs
import SchemeTheory.Divisors.Ramification.Defs
import SchemeTheory.Divisors.RatAmple.Defs
import SchemeTheory.Divisors.RatCartier.Defs
import SchemeTheory.Divisors.RatCartier.Pullback.Defs
import SchemeTheory.Divisors.RatLinearEquivalence.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Pullback.Defs
import SchemeTheory.Divisors.RegularPullback.Defs
import SchemeTheory.Divisors.RelativelyBig.Defs
import SchemeTheory.Divisors.RelativelyNef.Defs
import SchemeTheory.Divisors.StrictNormalCrossings.Defs
import SchemeTheory.Divisors.WeilDivisor.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FieldTrace.Defs
import SchemeTheory.MorphismsOfSchemes.KummerCover.Defs
import SchemeTheory.MorphismsOfSchemes.Birational.LogResolution.Defs
import SchemeTheory.Divisors.BirationalTransform.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.NormalModel.Discrepancy.Defs
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Defs
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Modules.ModulesLinearOver.Defs
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import AlgebraicSpaceTheory.ToricSpaces.Defs
import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor
import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
import SchemeTheory.Divisors.ReesAlgebra.BlowUp
import SchemeTheory.Divisors.EffectiveCartierAffineLocal
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekComposition
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.FiniteTwistedInverseImage
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekEtale
import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
import SchemeTheory.Divisors.Containing
import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.Birational.Stability
import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic
import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportTriangulated
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackCompositionPullbackData
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTopDegree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedSingleCounit
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.InfinitesimalNeighbourhoodImmersion
import SchemeTheory.Varieties.NumericalIntersection
import Preliminaries.DerivedCategories.Quotient
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.MoreOnAlgebra.Dualizing.Complex
import Preliminaries.MoreOnAlgebra.Excellent.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.OfHenselization
import Preliminaries.CommutativeAlgebra.KrullDimension.SystemOfParameters.Regular
import Preliminaries.MoreOnAlgebra.RegularRingHom
import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Hurwitz.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Hurwitz.Discrepancy
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FieldTrace.Basic
import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.CharZero

/-!
# The solution of the third-tier comparator for [Lan26m]: finite covers

The statements of `Preprints/Full/Lan26m.lean` on finite covers (Lemma 9.16 (3) and
Proposition 9.18),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Section 9: finite covers -/

section FiniteCovers

open DCAG.Duality AlgebraicGeometry.Scheme DCAG.ModuleSkyscraper

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {W V : Scheme.{u}} [IsIntegral W] [IsNormal W] [IsNoetherian W] [IsNoetherian V]
  [IsNormal V] {ω : quasiCoherentDerivedCategory W} (hW : IsExcellentOverRat W) (g : V ⟶ W)
  [IsFinite g] (hg : IsMaximallyDominating g) (hω : IsDualizingComplex ω.obj)
  (s : RationalSection ω.obj)

/-- The generic point of `W`, among the generic points. -/
local notation "η₀" =>
  (Subtype.mk (genericPoint W) (genericPoint_mem_genericPoints W) : genericPoints W)

include hW hω in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the generic stalks: they are the space of
`K`-linear maps from `L` to the generic stalk of $\omega_W$.

Source statement: "Moreover, the product of its stalks at the generic points of $V$ is
$\operatorname{Hom}_K(L,K) \otimes_K (\omega_W)_\eta$."

In the statements on Lemma 9.16 (3) and Proposition 9.18, `g` is a finite morphism of normal
Noetherian schemes which maps generic points to generic points, `K` is the function field of `W`
and `L` is the ring of rational functions on `V`; the normalization of `W` in a finite product of
finite extensions of `K` is such a morphism, by Lemma 9.16 (1).

Since $(\omega_W)_\eta$ has dimension one over `K`, the tensor product is
$\operatorname{Hom}_K(L, (\omega_W)_\eta)$.  A family `t` of elements of the stalks of
$H^m(g^!\omega)$ corresponds to the linear map `φ` with $\varphi(l) = \operatorname{Tr}_g(lt)$,
for the trace $\mathbf{R}g_*g^!\omega \to \omega$ of duality: this is
`AlgebraicGeometry.IsTraceFamily`.  The correspondence is bijective in every degree `m`. -/
theorem lem_vanishing_hurwitz_formula_generic_stalks (m : ℤ) :
    (∀ t, ∃! φ, IsTraceFamily (ω := ω) g hg m t φ) ∧
      ∀ φ, ∃! t, IsTraceFamily (ω := ω) g hg m t φ := by
  have : CharZero W.functionField := hW.charZero_stalk _
  exact bijective_isTraceFamily hω g hg m

include hW hω in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the generator of the generic stalks.

Source statement: "This is a free $L$-module of rank one with generator
$\operatorname{Tr}_{L/K} \otimes s$."

The family $t_0$ is $\operatorname{Tr}_{L/K} \otimes s$: it corresponds to the linear map
$l \mapsto \operatorname{Tr}_{L/K}(l)s$.  Every family is $l t_0$ for exactly one `l` in `L`. -/
theorem lem_vanishing_hurwitz_formula_generator
    {t₀ : ∀ ζ : genericPoints V, (modulesStalkFunctor V ζ.1).obj
      (cohomologySheaf ((properShriek g).obj ω).obj (s.degree η₀))}
    (h₀ : letI : Algebra W.functionField V.GenericFunctions :=
        (g.functionFieldPullback hg).hom.toAlgebra
      IsTraceFamily g hg _ t₀
        ((Algebra.trace W.functionField V.GenericFunctions).smulRight (s.val η₀)))
    (t : ∀ ζ : genericPoints V, (modulesStalkFunctor V ζ.1).obj
      (cohomologySheaf ((properShriek g).obj ω).obj (s.degree η₀))) :
    ∃! l : V.GenericFunctions, t = l • t₀ := by
  have : CharZero W.functionField := hW.charZero_stalk _
  exact existsUnique_smul_of_isTraceFamily_trace hω s g hg h₀ t

include hW hω in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the section
$\operatorname{Tr}_{L/K} \otimes s$: its components are nonzero, so it is a rational section of
$g^!\omega$, and it is the only one which corresponds to $l \mapsto \operatorname{Tr}_{L/K}(l)s$.

Source statement: "Finally, the canonical divisor $K_V$ associated with $g^!\omega^\bullet_W$ and
the components of $\operatorname{Tr}_{L/K} \otimes s$ satisfies […]." -/
theorem lem_vanishing_hurwitz_formula_section :
    ∃! s' : RationalSection ((properShriek g).obj ω).obj, IsFieldTraceSection g hg s s' := by
  have : CharZero W.functionField := hW.charZero_stalk _
  exact existsUnique_isFieldTraceSection hω s g hg

include hW hω hg in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the canonical sheaf.

Source statement: "Then the cohomology sheaf $\omega_V := \mathcal{H}^m(g^!\omega^\bullet_W)$ is the
canonical sheaf of every $V_i$ in the sense of \Cref{def:pairs}\eqref{def:pairs-canonical}."

The integer of Definition 9.9 (1) for a component is the degree of any rational section at its
generic point; for `W` this is the degree `m` of `s`. -/
theorem lem_vanishing_hurwitz_formula_canonical_sheaf
    (s' : RationalSection ((properShriek g).obj ω).obj) (ζ : genericPoints V) :
    s'.degree ζ = s.degree η₀ := by
  have : CharZero W.functionField := hW.charZero_stalk _
  exact degree_properShriek_eq hω s g hg s' ζ

/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the canonical divisor.

Source statement: "Finally, the canonical divisor $K_V$ associated with $g^!\omega^\bullet_W$ and
the components of $\operatorname{Tr}_{L/K} \otimes s$ satisfies
$K_V = g^\ast K_W + \sum_{P^\prime}(r_{P^\prime} - 1)P^\prime$, where the sum runs over all prime
divisors of $V$."

The section `s'` is $\operatorname{Tr}_{L/K} \otimes s$, and the sum is
`AlgebraicGeometry.ramificationDivisor`. -/
theorem lem_vanishing_hurwitz_formula {s' : RationalSection ((properShriek g).obj ω).obj}
    (hs' : IsFieldTraceSection g hg s s') :
    (s'.divisor (isDualizingComplex_properShriek g ω hω)).toRat =
      finitePullback g (s.divisor hω).toRat + (ramificationDivisor hW g hg ⟨ω, hω⟩).toRat := by
  exact toRat_divisor_eq_finitePullback_add hW g hg hω s hs'

include hW hω hg in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the ramified prime divisors.

Source statement: "In particular, $r_{P^\prime} = 1$ for all but finitely many $P^\prime$."

The prime divisors are given by their generic points `x`. -/
theorem lem_vanishing_hurwitz_formula_finitely_many :
    {x : V | coheight x = 1 ∧ g.ramificationIndex x ≠ 1}.Finite := by
  exact finite_setOf_ramificationIndex_ne_one hW g hg ⟨ω, hω⟩

variable {s' : RationalSection ((properShriek g).obj ω).obj}
  (hs' : IsFieldTraceSection g hg s s') {Δ : AlgebraicCycle W ℚ}

include hs' in
/-- **Proposition 9.18 (1)** (`prop:vanishing-finite-discrepancy`), the pullback.

Source statement: "The $\mathbb{Q}$-divisor $K_V + \Delta_V$ equals $g^\ast(K_W + \Delta_W)$".

The divisor $\Delta_V = g^*\Delta_W - \sum_{P'}(r_{P'} - 1)P'$ is
`AlgebraicGeometry.finiteBoundary`.  It is not needed that $K_W + \Delta_W$ is
`ℚ`-Cartier. -/
theorem prop_vanishing_finite_discrepancy_pullback :
    logCanonicalDivisor (isDualizingComplex_properShriek g ω hω) s'
      (finiteBoundary hW g hg ⟨ω, hω⟩ Δ) = finitePullback g (logCanonicalDivisor hω s Δ) := by
  exact logCanonicalDivisor_finiteBoundary hW g hg hω s hs'

include hs' in
/-- **Proposition 9.18 (1)** (`prop:vanishing-finite-discrepancy`), the second claim: the
`ℚ`-divisor $K_V + \Delta_V$ is `ℚ`-Cartier.

Source statement: "The $\mathbb{Q}$-divisor $K_V + \Delta_V$ equals $g^\ast(K_W + \Delta_W)$, and it
is $\mathbb{Q}$-Cartier." -/
theorem prop_vanishing_finite_discrepancy_pullback_rat_cartier
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    IsRatCartier (logCanonicalDivisor (isDualizingComplex_properShriek g ω hω) s'
      (finiteBoundary hW g hg ⟨ω, hω⟩ Δ)) := by
  exact isRatCartier_logCanonicalDivisor_finiteBoundary hW g hg hω s hs' hΔ

/-- **Proposition 9.18 (2)** (`prop:vanishing-finite-discrepancy`), the discrepancies of a finite
cover.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism with $Y$ normal. Consider
the morphisms $g_Y\colon Y_L \to Y$ and $h_L\colon Y_L \to V$ of \Cref{lem:vanishing-finite-models}.
Let $G^\prime$ be a prime divisor of $Y_L$ with image $G := g_Y(G^\prime)$ and ramification index
$r$ under $g_Y$. Then $a(G^\prime,V,\Delta_V) + 1 = r(a(G,W,\Delta_W) + 1)$."

This is stated for every commutative square $h \circ g_Y = g \circ h_L$ of normal Noetherian
schemes with `g` and `gY` finite and `h` and `hL` proper and birational; the one of Lemma 9.17 is
such a square.  The section `s'` is $\operatorname{Tr}_{L/K} \otimes s$, and `y` is the generic
point of $G'$.  That $K_V + \Delta_V$ is `ℚ`-Cartier is part (1), so `hV` is no condition. -/
theorem prop_vanishing_finite_discrepancy_formula {Y Z : Scheme.{u}} [IsNoetherian Y] [IsNormal Y]
    [IsNoetherian Z] [IsNormal Z] {h : Y ⟶ W} [IsProper h] {gY : Z ⟶ Y} [IsFinite gY] {hL : Z ⟶ V}
    [IsProper hL] (hsq : gY ≫ h = hL ≫ g) (hh : IsBirational h) (hhL : IsBirational hL)
    (hs' : IsFieldTraceSection g hg s s') (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ))
    (hV : IsRatCartier (logCanonicalDivisor (isDualizingComplex_properShriek g ω hω) s'
      (finiteBoundary hW g hg ⟨ω, hω⟩ Δ))) {y : Z} (hy : coheight y = 1) :
    discrepancy hL hhL (isDualizingComplex_properShriek g ω hω) s' hV y + 1 =
      gY.ramificationIndex y * (discrepancy h hh hω s hΔ (gY y) + 1) := by
  exact discrepancy_finiteBoundary_add_one hsq hW hg hh hhL hω s hs' hΔ hy

end FiniteCovers

end

end Lan26m
