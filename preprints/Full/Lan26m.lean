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

/-!
# The numbered results of [Lan26m] proved in the third tier

Each numbered result of [Lan26m] whose tagged declaration needs the modules of
`DerivedCategoriesAndAlgebraicGeometryFull`,
stated against the vocabulary of the `Defs.lean` files it imports and proved by `sorry`: the
challenge of Lake's comparator `comparator/Full/Lan26m.json`, whose solution is
`test/Comparator/Full/Lan26m.lean`.  A theorem is named after the label of its result.
The results not stated are listed, with the reason, in `preprints/Lan26m.todo`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
open DCAG.DirectImageLocalization
open DCAG.IntegralTransform DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Definition 2.7** (`def:unit-condition`), second form: the unit `𝒪_X ⟶ Rf_*𝒪_Y` is an
isomorphism if and only if `𝒪_X ⟶ f_*𝒪_Y` is an isomorphism and `R^i f_*𝒪_Y = 0` for `i > 0`. -/
theorem def_unit_condition (f : Y ⟶ X) : IsStructureUnitIso f ↔
    IsIso (structureMap f) ∧ ∀ i : ℕ, 0 < i →
      IsZero (moduleHigherPushforward B S hS f (SheafOfModules.unit _) i) := by
  sorry

/-- **Remark 2.8**: if there is an isomorphism `𝒪_X ≅ Rf_*𝒪_Y`, then the unit is an isomorphism.

Source statement: Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  If
there exists an isomorphism $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ in $D(X)$, then it
need not be the unit of the adjunction between $\mathbf{L}f^\ast$ and $\mathbf{R}f_\ast$.
Nevertheless, the unit is then an isomorphism.

It holds for every morphism of algebraic spaces. -/
theorem remark_2_8 (f : Y ⟶ X) (e : structureObj X ≅ (push f).obj (structureObj Y)) :
    IsStructureUnitIso f := by
  sorry

/-- **Lemma 2.9 (1)** (`lem:basic-r`): for a proper morphism `f : Y ⟶ X` to a Noetherian algebraic
space there is `r ≥ 0` such that `Rf_*` maps the objects of `D_qc(Y)` in degrees `≤ m` to objects of
`D_qc(X)` in degrees `≤ m + r`, for every `m`.

Source statement: There exists an integer $r \geq 0$ such that $\mathbf{R}f_\ast$ maps
$D^{\leq 0}_{\operatorname{qc}}(Y)$ into $D^{\leq r}_{\operatorname{qc}}(X)$.

The printed statement is the case `m = 0`; the others follow by shifting. -/
theorem lem_basic_r (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    ∃ r : ℕ, ∀ E : D B S hS Y, Dqc Y E → ∀ m : ℤ, E.IsLE m →
      Dqc X ((push f).obj E) ∧ ((push f).obj E).IsLE (m + r) := by
  sorry

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), first claim: for a proper morphism `f : Y ⟶ X` to a
Noetherian algebraic space, `Rf_*` maps `D^-_coh(Y)` into `D^-_coh(X)`.  The objects of `D^-_coh`
are the pseudo-coherent ones (Stacks 08IK), and `Rf_*` preserves these by
`DCAG.Openness.isPseudoCoherent_push_of_isProper`.

Source statement: The functor $\mathbf{R}f_\ast$ maps $D^-_{\operatorname{coh}}(Y)$ into
$D^-_{\operatorname{coh}}(X)$. -/
theorem lem_basic_coh_bounded_above (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DminusCoh Y ≤ (DminusCoh X).inverseImage (push f) := by
  sorry

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), second claim: for a proper morphism `f : Y ⟶ X` to a
Noetherian algebraic space, `Rf_*` maps `D^b_coh(Y)` into `D^b_coh(X)`.

Source statement: The functor $\mathbf{R}f_\ast$ maps [...] $D^b_{\operatorname{coh}}(Y)$ into
$D^b_{\operatorname{coh}}(X)$. -/
theorem lem_basic_coh_bounded (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DbCoh Y ≤ (DbCoh X).inverseImage (push f) := by
  sorry

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), third claim: `Rf_*` maps objects supported in `|f|⁻¹(T)` to
objects supported in the closed subset `T`.  It holds for every morphism of algebraic spaces.

Source statement: It maps objects supported in $|f|^{-1}(T)$ to objects supported in $T$. -/
theorem lem_basic_coh_supports (f : Y ⟶ X) {T : Set (Pts X)} (hT : IsClosed T) {E : D B S hS Y}
    (hs : supp Y E ⊆ ptsMap f ⁻¹' T) : supp X ((push f).obj E) ⊆ T := by
  sorry

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), last claim: `Rf_*` maps `D^b_{coh,|f|⁻¹(T)}(Y)` into
`D^b_{coh,T}(X)`.

Source statement: In particular, $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ is mapped into
$D^b_{\operatorname{coh},T}(X)$. -/
theorem lem_basic_coh_bounded_with_supports (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {T : Set (Pts X)} (hT : IsClosed T) :
    DbCohSupported Y (ptsMap f ⁻¹' T) ≤ (DbCohSupported X T).inverseImage (push f) := by
  sorry

/-- **Lemma 2.9 (3)** (`lem:basic-pullback`), first claim: `Lf^*` maps `D^-_coh(X)` into
`D^-_coh(Y)`, for every morphism `f : Y ⟶ X` of Noetherian algebraic spaces.

Source statement: The functor $\mathbf{L}f^\ast$ maps $D^-_{\operatorname{coh}}(X)$ into
$D^-_{\operatorname{coh}}(Y)$. -/
theorem lem_basic_pullback_bounded_above (f : Y ⟶ X) (hY : IsNoetherianSpace Y)
    (hX : IsNoetherianSpace X) :
    DminusCoh X ≤ (DminusCoh Y).inverseImage (pull f) := by
  sorry

/-- **Lemma 2.9 (3)** (`lem:basic-pullback`), second claim: `Lf^*` maps objects supported in `T` to
objects supported in `|f|⁻¹(T)`.  It holds for every morphism of algebraic spaces and every subset
`T`.

Source statement: The functor $\mathbf{L}f^\ast$ maps [...] objects supported in $T$ to objects
supported in $|f|^{-1}(T)$. -/
theorem lem_basic_pullback_supports (f : Y ⟶ X) {T : Set (Pts X)} {E : D B S hS X}
    (hs : supp X E ⊆ T) :
    supp Y ((pull f).obj E) ⊆ ptsMap f ⁻¹' T := by
  sorry

/-- **Lemma 2.9 (4)** (`lem:basic-projection`), the projection formula: for a proper morphism
`f : Y ⟶ X`, `F ∈ D_qc(Y)` and `E ∈ D_qc(X)`, the projection morphism
`Rf_*F ⊗^L E ⟶ Rf_*(F ⊗^L Lf^*E)` is an isomorphism.

Source statement: For $F \in D_{\operatorname{qc}}(Y)$ and $E \in D_{\operatorname{qc}}(X)$, the
projection morphism $\mathbf{R}f_\ast F \otimes^{\mathbf{L}} E \to
\mathbf{R}f_\ast(F \otimes^{\mathbf{L}} \mathbf{L}f^\ast E)$ is an isomorphism. -/
theorem lem_basic_projection (f : Y ⟶ X) (hf : IsProperHom f) {F : D B S hS Y} (hF : Dqc Y F)
    {E : D B S hS X} (hE : Dqc X E) : IsIso (smallEtaleProjectionFormulaMap B S hS f F E) := by
  sorry

/-- **Lemma 2.9 (5)** (`lem:basic-unit`), first claim: let `f : Y ⟶ X` be a proper morphism that
satisfies `𝒪_X ≅ Rf_*𝒪_Y`.  Then the unit `E ⟶ Rf_*Lf^*E` is an isomorphism for every
`E ∈ D_qc(X)`.

Source statement: Suppose that $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.
Then the unit $\eta_E\colon E \to \mathbf{R}f_\ast\mathbf{L}f^\ast E$ is an isomorphism for every
$E \in D_{\operatorname{qc}}(X)$. -/
theorem lem_basic_unit {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f)
    {E : D B S hS X} (hE : Dqc X E) : IsIso ((pullPushAdj f).unit.app E) := by
  sorry

/-- **Lemma 2.9 (5)** (`lem:basic-unit`), second claim: a proper morphism `f : Y ⟶ X` that satisfies
`𝒪_X ≅ Rf_*𝒪_Y` is surjective.

Source statement: Moreover, $f$ is surjective. -/
theorem lem_basic_unit_surjectivity {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f) :
    Function.Surjective (ptsMap f) := by
  sorry

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), first claim: let `f : Y ⟶ X` be a proper morphism to a
Noetherian algebraic space that satisfies `𝒪_X ≅ Rf_*𝒪_Y`, let `E ∈ D^-_coh(Y)`, and let `C` be a
cone of the counit `Lf^*Rf_*E ⟶ E`.  Then `C ∈ D^-_coh(Y)` and `Rf_*C = 0`.

Source statement: Suppose that $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.
Let $B \in D^-_{\operatorname{coh}}(Y)$. Consider a distinguished triangle
$\mathbf{L}f^\ast\mathbf{R}f_\ast B \xrightarrow{\epsilon_B} B \to C_B \to
\mathbf{L}f^\ast\mathbf{R}f_\ast B[1]$. Then $C_B \in D^-_{\operatorname{coh}}(Y)$ and
$\mathbf{R}f_\ast C_B = 0$. -/
theorem lem_basic_factor {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧} (h : IsStructureUnitIso f)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hE : DminusCoh Y E)
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _) :
    DminusCoh Y C ∧ IsZero ((push f).obj C) := by
  sorry

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), supports: if `E` is supported in `|f|⁻¹(T)` for a closed
subset `T ⊆ |X|`, then so is every cone of the counit `Lf^*Rf_*E ⟶ E`.  It holds for every morphism
`f` of algebraic spaces and every `E ∈ D(Y)`.

Source statement: Moreover, if $B$ is supported in $|f|^{-1}(T)$, then so is $C_B$. -/
theorem lem_basic_factor_supports {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _)
    {T : Set (Pts X)} (hT : IsClosed T) (hs : supp Y E ⊆ ptsMap f ⁻¹' T) :
    supp Y C ⊆ ptsMap f ⁻¹' T := by
  sorry

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), last claim: a morphism `α : E ⟶ E'` in `D(Y)` with
`Rf_*α = 0` factors through every cone `E ⟶ C` of the counit `Lf^*Rf_*E ⟶ E`.  It holds for every
morphism `f` of algebraic spaces and every `E ∈ D(Y)`.

Source statement: Furthermore, every morphism $\alpha\colon B \to D$ in $D(Y)$ with
$\mathbf{R}f_\ast(\alpha) = 0$ factors through $B \to C_B$. -/
theorem lem_basic_factor_factorization {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _) {E' : D B S hS Y}
    (α : E ⟶ E') (hα : (push f).map α = 0) : ∃ β : C ⟶ E', p ≫ β = α := by
  sorry

/-- **Lemma A.2** (`lem:appendix-generation-amplitude`), first claim: let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces whose fibres have dimension at most `e`.  Then
`R^j f_* G = 0` for every coherent `𝒪_Y`-module `G` and `j > e`.

Source statement: Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
Suppose that $e \geq 0$ is an integer such that the fiber
$Y \times_X \operatorname{Spec}(\kappa(x))$ is empty or of dimension at most $e$ for every
$x \in |X|$.  Then
$\mathbf{R}^jf_\ast\mathcal{G} = 0$ for every coherent $\mathcal{O}_Y$-module $\mathcal{G}$ and
$j > e$. -/
theorem lem_appendix_generation_amplitude {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {e : ℕ} (he : FibreDimensionLE f hX.2.1 e)
    {G : Space.Modules.{u, u} B S hS Y.1 Y.2} (hG : coh Y G)
    {j : ℕ} (hj : e < j) : IsZero (moduleHigherPushforward B S hS f G j) := by
  sorry

/-- **Lemma A.2** (`lem:appendix-generation-amplitude`), second claim: let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces whose fibres have dimension at most `e`.  Then `Rf_* E` lies
in degrees `≤ m + e` for every `E ∈ D^-_coh(Y)` in degrees `≤ m`.

Source statement: Moreover, $\mathbf{R}f_\ast E \in D^{\leq m+e}(X)$ for every integer $m$ and
$E \in D^-_{\operatorname{coh}}(Y) \cap D^{\leq m}(Y)$. -/
theorem lem_appendix_generation_amplitude_complexes {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {e : ℕ} (he : FibreDimensionLE f hX.2.1 e)
    {E : D B S hS Y} (hE : DminusCoh Y E) {m : ℤ}
    (hm : E.IsLE m) : ((push f).obj E).IsLE (m + e) := by
  sorry

/-! ### Birational morphisms -/

section

variable {f : Y ⟶ X} {V : AlgebraicSpaces B S hS} {a : V ⟶ Y}

/-- **Lemma 8.4 (1), first claim** (`lem:birational-basic-restrict`).  A proper birational morphism
is surjective.

Source statement: Let $h \colon \widetilde{X} \to X$ be a proper birational morphism of Noetherian
algebraic spaces. [...] The morphism $h$ is surjective.

The spaces need not be Noetherian. -/
theorem lem_birational_basic_restrict_surjectivity (h : IsBirationalHom f) (hf : IsProperHom f) :
    Function.Surjective (ptsMap f) := by
  sorry

/-- **Lemma 8.4 (1), second claim** (`lem:birational-basic-restrict`).  The restriction of a proper
birational morphism to an open subspace is proper and birational.

Source statement: For every open subspace $X' \subseteq X$, the restriction
$\widetilde{X} \times_X X' \to X'$ of $h$ is proper and birational. -/
theorem lem_birational_basic_restrict_open_subspaces {X' : AlgebraicSpaces B S hS}
    (h : IsBirationalHom f) (hf : IsProperHom f) (hX : IsNoetherianSpace X) (c : X' ⟶ X)
    (hc : IsOpenImmersion B S hS c.hom) :
    IsProperHom (pullback.snd f c) ∧ IsBirationalHom (pullback.snd f c) := by
  sorry

/-- **Lemma 8.4 (2), first claim** (`lem:birational-basic-integral`).  Let $Y \to X$ be a proper
birational morphism of Noetherian algebraic spaces.  If $X$ is integral and $Y$ is reduced, then $Y$
is integral.

Source statement: Suppose that $X$ is integral and $\widetilde{X}$ is reduced.  Then
$\widetilde{X}$ is integral. -/
theorem lem_birational_basic_integral (h : IsBirationalHom f) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hXi : IsIntegralSpace B S hS X.1)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsReduced T)) :
    IsIntegralSpace B S hS Y.1 := by
  sorry

/-- **Lemma 8.4 (2), second and third claims** (`lem:birational-basic-integral`).  Let $f \colon Y
\to X$ be a birational morphism to a Noetherian algebraic space, let $x$ be a generic point of $|X|$
and $y_0$ one of $|Y|$.  Then $y_0$ is the only point of $|Y|$ which maps to $x$.

Source statement: Suppose that $X$ is integral and $\widetilde{X}$ is reduced. Then [...] $|h|$
maps the generic point of $|\widetilde{X}|$ to the generic point of $|X|$. Moreover, no other
point of $|\widetilde{X}|$ maps to the generic point of $|X|$.

Here $|Y|$ has a generic point because it is irreducible (`irreducibleSpace_pts`) and sober. -/
theorem lem_birational_basic_integral_generic_points (h : IsBirationalHom f)
    (hX : IsNoetherianSpace X) {x : Pts X}
    (hx : IsGenericPoint x Set.univ) {y₀ : Pts Y} (hy₀ : IsGenericPoint y₀ Set.univ) (y : Pts Y) :
    ptsMap f y = x ↔ y = y₀ := by
  sorry

/-- **Lemma 8.4 (3), first claim** (`lem:birational-basic-composite`).  The composite of two
birational morphisms is birational.

Source statement: If $a \colon V \to \widetilde{X}$ is a proper birational morphism of
Noetherian algebraic spaces, then $h \circ a$ is birational.

The morphisms need not be proper, and the spaces need not be Noetherian. -/
theorem lem_birational_basic_composite (ha : IsBirationalHom a)
    (h : IsBirationalHom f) : IsBirationalHom (a ≫ f) := by
  sorry

/-- **Lemma 8.4 (3), second claim** (`lem:birational-basic-composite`).  Let $a \colon V \to Y$ and
$f \colon Y \to X$ be morphisms such that $f$ and $f \circ a$ are birational.  Then $a$ is
birational.

Source statement: [...] if $a_2 \colon V \to X_2$ and $h_2 \colon X_2 \to X$ are proper morphisms
of Noetherian algebraic spaces such that $h_2$ and $h_2 \circ a_2$ are birational, then $a_2$ is
birational.

The morphisms need not be proper, and the spaces need not be Noetherian. -/
theorem lem_birational_basic_composite_cancellation (h : IsBirationalHom f) (hc : IsBirationalHom
    (a ≫ f)) : IsBirationalHom a := by
  sorry

/-- **Lemma 8.4 (4)** (`lem:birational-basic-flat`).  The base change of a proper birational
morphism of Noetherian algebraic spaces along a flat morphism is proper and birational.

Source statement: Let $c \colon X' \to X$ be a flat morphism of Noetherian algebraic spaces.  Then
the projection $\widetilde{X} \times_X X' \to X'$ is proper and birational.

The space $X'$ need not be Noetherian. -/
theorem lem_birational_basic_flat {X' : AlgebraicSpaces B S hS} (h : IsBirationalHom f)
    (hf : IsProperHom f) (hX : IsNoetherianSpace X) (c : X' ⟶ X) (hc : IsFlatHom c) :
    IsProperHom (pullback.snd f c) ∧ IsBirationalHom (pullback.snd f c) := by
  sorry

/-- **Remark 8.3** (`rem:birational-schemes`): a proper morphism of Noetherian schemes is birational
as a morphism of algebraic spaces if and only if it is birational as a morphism of schemes.

Source statement: Let $h\colon \widetilde{X} \to X$ be a proper morphism of Noetherian schemes.
Then $h$ is birational in the sense of \Cref{def:birational-morphism} if, and only if, it is
birational in the sense of
\cite[\href{https://stacks.math.columbia.edu/tag/01RO}{Tag 01RO}]{StacksProject}. -/
theorem rem_birational_schemes {V T : BigFppfOver B S hS} (h : V ⟶ T)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)] :
    IsBirationalHom (schemeSpaceMap h) ↔
      _root_.AlgebraicGeometry.IsBirational ((BigFppfOver.toScheme B S hS).map h) := by
  sorry

/-- **Remark 8.19** (`rem:birational-definitions`), the condition: let `h : V ⟶ T` be a proper
birational morphism from a reduced scheme to a normal locally Noetherian scheme.  Then
`𝒪_T ≅ Rh_*𝒪_V` if and only if `R^i h_*𝒪_V = 0` for `i > 0`.

Source statement: "Thus, for regular $\widetilde{X}$, the condition
$\mathcal{O}_X \cong \mathbf{R}h_\ast\mathcal{O}_{\widetilde{X}}$ means that
$\mathbf{R}^ih_\ast\mathcal{O}_{\widetilde{X}} = 0$ for $i > 0$."

A regular scheme is reduced.  The direct images `R^i h_*` are those of modules on the Zariski
sites. -/
theorem rem_birational_definitions_vanishing {V T : BigFppfOver B S hS} {h : V ⟶ T}
    (hb : _root_.AlgebraicGeometry.IsBirational ((BigFppfOver.toScheme B S hS).map h))
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)]
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsNormal ((BigFppfOver.toScheme B S hS).obj T)]
    [IsReduced ((BigFppfOver.toScheme B S hS).obj V)] :
    IsStructureUnitIso (schemeSpaceMap h) ↔ ∀ i : ℕ, 0 < i →
      IsZero (((Scheme.Modules.pushforward ((BigFppfOver.toScheme B S hS).map h)).rightDerived
        i).obj (SheafOfModules.unit _)) := by
  sorry

end

/-! ### Birational morphisms at the local rings of a scheme -/

section

variable {T : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ yonedaSpace B S hS T) (p : (BigFppfOver.toScheme B S hS).obj T)

/-- **Lemma 8.4 (1), third claim** (`lem:birational-basic-restrict`).  The base change of a proper
birational morphism to a Noetherian scheme along the spectrum of a local ring is proper and
birational.

Source statement: If $X$ is a scheme and $x \in X$, then the projection $\widetilde{X}
\times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to \operatorname{Spec}(\mathcal{O}_{X,x})$ is
proper and birational. -/
theorem lem_birational_basic_restrict_local_rings {T : BigFppfOver B S hS}
    {Y : AlgebraicSpaces B S hS}
    {f : Y ⟶ yonedaSpace B S hS T} (h : IsBirationalHom f) (hf : IsProperHom f)
    (hT : IsNoetherianSpace (yonedaSpace B S hS T))
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsProperHom (pullback.snd f (stalkHom T p)) ∧
      IsBirationalHom (pullback.snd f (stalkHom T p)) := by
  sorry

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), reduced algebraic spaces.

Source statement: [...] if $\widetilde{X}$ is reduced [...], then so is $\widetilde{X} \times_X
\operatorname{Spec}(\mathcal{O}_{X,x})$.

The hypotheses that the spaces are Noetherian are not needed. -/
theorem lem_birational_basic_restrict_reduced
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V)) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ IsReduced V) := by
  sorry

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), normal algebraic spaces.

Source statement: [...] if $\widetilde{X}$ is [...] normal [...], then so is $\widetilde{X}
\times_X \operatorname{Spec}(\mathcal{O}_{X,x})$.

The hypotheses that the spaces are Noetherian are not needed. -/
theorem lem_birational_basic_restrict_normal
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsNormal V)) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ IsNormal V) := by
  sorry

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), regular algebraic spaces.

Source statement: [...] if $\widetilde{X}$ is [...] regular[...], then so is $\widetilde{X}
\times_X \operatorname{Spec}(\mathcal{O}_{X,x})$.

The algebraic space $\widetilde{X}$ is locally Noetherian because it is regular; no hypothesis on
$X$ is needed. -/
theorem lem_birational_basic_restrict_regular (h : IsRegularSpace Y) :
    IsRegularSpace (pullback f (stalkHom T p)) := by
  sorry

/-- **Lemma 8.4 (1), fifth claim** (`lem:birational-basic-restrict`).  Let $V \to T$ be a morphism
of schemes and $p$ a point of $T$.  Then $V \times_T \operatorname{Spec}(\mathcal{O}_{T,p})$ is a
scheme and each of its local rings is isomorphic to a local ring of $V$.

Source statement: [...] if $\widetilde{X}$ is a scheme, then every local ring of $\widetilde{X}
\times_X \operatorname{Spec}(\mathcal{O}_{X,x})$ is isomorphic to a local ring of
$\widetilde{X}$. -/
theorem lem_birational_basic_restrict_schemes {V : BigFppfOver B S hS}
    (f : yonedaSpace B S hS V ⟶ yonedaSpace B S hS T) :
    ∃ W : BigFppfOver B S hS, Nonempty (pullback f (stalkHom T p) ≅ yonedaSpace B S hS W) ∧
      ∀ w : (BigFppfOver.toScheme B S hS).obj W, ∃ v : (BigFppfOver.toScheme B S hS).obj V,
        Nonempty (((BigFppfOver.toScheme B S hS).obj W).presheaf.stalk w ≅
          ((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) := by
  sorry

end

/-! ### Morphisms with fibres of dimension at most two -/

section

variable {f : Y ⟶ X}

/-- **Lemma A.3 (1)** (`lem:appendix-generation-acyclic-pullback`): let `f : Y ⟶ X` be a proper
morphism to a Noetherian algebraic space that satisfies `𝒪_X ≅ Rf_*𝒪_Y` and whose fibres have
dimension at most `2`.  Then `R^j f_*(f^*N) = 0` for every coherent `𝒪_X`-module `N` and `j > 0`.

Source statement: Suppose that $\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every
$x \in |X|$. [...] For every coherent $\mathcal{O}_X$-module $\mathcal{N}$, we have
$\mathbf{R}^jf_\ast(f^\ast\mathcal{N}) = 0$ for all $j > 0$. -/
theorem lem_appendix_generation_acyclic_pullback (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    (N : Space.Modules.{u, u} B S hS X.1 X.2) (hN : coh X N) {j : ℕ} (hj : 0 < j) :
    IsZero (moduleHigherPushforward B S hS f ((modulePullback B S hS f).obj N) j) := by
  sorry

/-- **Lemma A.3 (2)** (`lem:appendix-generation-acyclic-cover`): under the same hypotheses, every
coherent `𝒪_Y`-module `F` has a morphism `c : G ⟶ F` from a coherent module `G` with
`R^j f_*G = 0` for `j > 0` such that `f_*(c)` is an isomorphism; and `G` is supported in
`|f|⁻¹(Z)` for every closed subset `Z ⊆ |X|` for which `F` is.

Source statement: Let $\mathcal{F}$ be a coherent $\mathcal{O}_Y$-module.  Then there exist a
coherent $\mathcal{O}_Y$-module $\mathcal{G}$ and a morphism $c\colon \mathcal{G} \to \mathcal{F}$
such that $\mathbf{R}^jf_\ast\mathcal{G} = 0$ for all $j > 0$ and
$f_\ast(c)\colon f_\ast\mathcal{G} \to f_\ast\mathcal{F}$ is an isomorphism.  If $\mathcal{F}$ is
supported in $|f|^{-1}(Z)$ for a closed subset $Z \subseteq |X|$, then so is $\mathcal{G}$.

One module `G` serves all closed subsets `Z`. -/
theorem lem_appendix_generation_acyclic_cover (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    (F : Space.Modules.{u, u} B S hS Y.1 Y.2) (hF : coh Y F) :
    ∃ (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (c : G ⟶ F), coh Y G ∧
      (∀ j : ℕ, 0 < j → IsZero (moduleHigherPushforward B S hS f G j)) ∧
      IsIso ((modulePushforward B S hS f).map c) ∧
      ∀ Z : Set (Pts X), IsClosed Z → supp Y ((singleFunctor _ 0).obj F) ⊆ ptsMap f ⁻¹' Z →
        supp Y ((singleFunctor _ 0).obj G) ⊆ ptsMap f ⁻¹' Z := by
  sorry

/-- **Lemma A.4** (`lem:cd2-surjective`): under the same hypotheses, let `Z ⊆ |X|` be closed,
`M ∈ D^b_{coh,Z}(X)` and `n ∈ ℤ`.  Then there is a morphism `q : Lf^*M ⟶ Q` with
`Q ∈ D^b_{coh,|f|⁻¹(Z)}(Y)` such that `Rf_*(q)` is an isomorphism and the cone of `q` lies in
degrees `≤ n`.

Source statement: Let $Z \subseteq |X|$ be a closed subset.  Pick
$M \in D^b_{\operatorname{coh},Z}(X)$ and an integer $n$.  Then there exist an object
$Q \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$ and a morphism $q\colon \mathbf{L}f^\ast M \to Q$
such that $\mathbf{R}f_\ast(q)$ is an isomorphism and
$\operatorname{cone}(q) \in D^{\leq n}(Y)$. -/
theorem lem_cd2_surjective (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)}
    (hZ : IsClosed Z) {M : D B S hS X} (hM : DbCohSupported X Z M) (n : ℤ) :
    ∃ (Q C : D B S hS Y) (q : (pull f).obj M ⟶ Q) (p : Q ⟶ C)
      (d : C ⟶ ((pull f).obj M)⟦(1 : ℤ)⟧), DbCohSupported Y (ptsMap f ⁻¹' Z) Q ∧
        IsIso ((push f).map q) ∧ Triangle.mk q p d ∈ distTriang _ ∧ C.IsLE n := by
  sorry

/-- **Lemma A.4** (`lem:cd2-surjective`), last claim: under the same hypotheses, every object of
`D^b_{coh,Z}(X)` is isomorphic to `Rf_*Q` for some `Q ∈ D^b_{coh,|f|⁻¹(Z)}(Y)`.

Source statement: In particular, $M \cong \mathbf{R}f_\ast Q$. -/
theorem lem_cd2_surjective_in_particular (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)}
    (hZ : IsClosed Z) {M : D B S hS X} (hM : DbCohSupported X Z M) :
    ∃ Q : D B S hS Y, DbCohSupported Y (ptsMap f ⁻¹' Z) Q ∧ Nonempty (M ≅ (push f).obj Q) := by
  sorry

end

/-! ### The dimension of the fibres -/

section

variable {f : Y ⟶ X}

/-- **Lemma A.6** (`lem:appendix-generation-dimension`): a point of a fibre whose closure has the
largest possible dimension.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  Pick
$x \in |f|(|Y|)$.  Then there exists a point $y \in |Y|$ with $|f|(y) = x$ and
$\dim \overline{\{y\}} = \dim (Y \times_X \operatorname{Spec}(\kappa(x))) +
\dim \overline{\{x\}}$."

The space $Y$ is Noetherian because $f$ is proper and $X$ is Noetherian; the morphism
$\operatorname{Spec}(\kappa(x)) \to X$ is `Openness.residueRepresentative`. -/
theorem lem_appendix_generation_dimension (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : x ∈ Set.range (ptsMap f)) :
    ∃ y : Pts Y, ptsMap f y = x ∧ topologicalKrullDim (closure ({y} : Set (Pts Y))) =
      dimension B S hS (pullback f (Openness.residueRepresentative hX.2.1 x).hom).1
        (pullback f (Openness.residueRepresentative hX.2.1 x).hom).2 +
      topologicalKrullDim (closure ({x} : Set (Pts X))) := by
  sorry

/-- **Corollary A.7** (`cor:appendix-generation-threefold`).  The fibres of a proper birational
morphism of integral Noetherian algebraic spaces have dimension at most $2$ if the source has
dimension at most $3$.

Source statement: Let $f \colon Y \to X$ be a proper birational morphism of integral Noetherian
algebraic spaces.  Suppose that $\dim Y \leq 3$.  Then
$\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$. -/
theorem cor_appendix_generation_threefold (h : IsBirationalHom f) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hXi : IsIntegralSpace B S hS X.1) (hYi : IsIntegralSpace B S hS Y.1)
    (hd : dimension B S hS Y.1 Y.2 ≤ 3) :
    FibreDimensionLE f hX.2.1 2 := by
  sorry

end

/-! ### Verdier quotients and exact functors -/

section

open Functor

variable {C D C' E : Type*} [Category* C] [Category* D] [Category* C'] [Category* E]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Lemma 2.1 (1)** (`lem:preliminaries-verdier-morphism`): a morphism is zero in the Verdier
quotient by a triangulated subcategory `A` if and only if it factors through an object of `A`.

Source statement: A morphism $\varphi$ of $\mathcal{D}$ satisfies $Q(\varphi) = 0$ if, and only
if, $\varphi$ factors through an object of $\mathcal{K}$. -/
theorem lem_preliminaries_verdier_morphism [CategoryTheory.IsTriangulated C] (A : ObjectProperty C)
    [A.IsTriangulated] {M N : C} (φ : M ⟶ N) :
    A.trW.Q.map φ = 0 ↔ ∃ (K : C) (_ : A K) (a : M ⟶ K) (b : K ⟶ N), a ≫ b = φ := by
  sorry

/-- **Lemma 2.1 (2)** (`lem:preliminaries-verdier-object`): an object is zero in the Verdier
quotient by a triangulated subcategory `A` closed under direct summands if and only if it lies in
`A`.

Source statement: Suppose that $\mathcal{K}$ is thick.  Then an object $B \in \mathcal{D}$
satisfies $Q(B) \cong 0$ if, and only if, $B \in \mathcal{K}$. -/
theorem lem_preliminaries_verdier_object [CategoryTheory.IsTriangulated C] (A : ObjectProperty C)
    [A.IsTriangulated] [A.IsStableUnderRetracts] (M : C) : IsZero (A.trW.Q.obj M) ↔ A M := by
  sorry

/-- **Lemma 2.1 (3)** (`lem:preliminaries-verdier-universal`): an exact functor `F` which sends
the objects of `A` to zero factors through the Verdier quotient by `A` by exactly one functor.

Source statement: Let $\Psi\colon \mathcal{D} \to \mathcal{C}$ be an exact functor of triangulated
categories with $\Psi(K) \cong 0$ for all $K \in \mathcal{K}$.  Then $\Psi$ factors uniquely as
$\Psi = \Psi^\prime \circ Q$. -/
theorem lem_preliminaries_verdier_universal {A : ObjectProperty C} (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] (hF : A ≤ F.kernel) : ∃! G : A.trW.Localization ⥤ D, A.trW.Q ⋙ G = F := by
  sorry

/-- **Lemma 2.1 (3)** (`lem:preliminaries-verdier-universal`), uniqueness up to isomorphism: every
functor `G` with `Q ⋙ G ≅ F` is isomorphic to the functor given by `F`, by exactly one isomorphism
compatible with the two composites.

Source statement: Then $\Psi$ factors uniquely as $\Psi = \Psi^\prime \circ Q$. -/
theorem lem_preliminaries_verdier_universal_uniqueness {A : ObjectProperty C} (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] (hF : A ≤ F.kernel) (q : C ⥤ C') [q.IsLocalization A.trW]
    (G : C' ⥤ D) (α : q ⋙ G ≅ F) : ∃! e : G ≅ F.liftVerdierQuotient hF q,
      whiskerLeft q e.hom ≫ (F.liftVerdierQuotientIso hF q).hom = α.hom := by
  sorry

/-- **Lemma 2.1 (3)** (`lem:preliminaries-verdier-universal`), exactness: the functor on the
Verdier quotient given by `F` is exact.

Source statement: Then $\Psi$ factors uniquely as $\Psi = \Psi^\prime \circ Q$ with
$\Psi^\prime\colon \mathcal{D}/\mathcal{K} \to \mathcal{C}$ exact. -/
theorem lem_preliminaries_verdier_universal_exactness [CategoryTheory.IsTriangulated C]
    {A : ObjectProperty C} [A.IsTriangulated] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : A ≤ F.kernel) : (F.liftVerdierQuotient hF A.trW.Q).IsTriangulated := by
  sorry

/-- **Lemma 2.1 (4)** (`lem:preliminaries-verdier-natural`): the natural transformations between
two functors on the Verdier quotient are those between their composites with the quotient functor.

Source statement: Let $F$ and $G$ be functors from $\mathcal{D}/\mathcal{K}$ to a category
$\mathcal{C}$.  Then every natural transformation $F \circ Q \to G \circ Q$ is a natural
transformation $F \to G$. -/
theorem lem_preliminaries_verdier_natural (A : ObjectProperty C) (F G : A.trW.Localization ⥤ E) :
    Function.Bijective (fun τ : F ⟶ G ↦ whiskerLeft A.trW.Q τ) := by
  sorry

/-- **Lemma 2.2 (1)** (`lem:thick-conservative`): an exact functor which sends no nonzero object
to zero reflects isomorphisms.

Source statement: Let $\Psi\colon \mathcal{A} \to \mathcal{S}$ be an exact functor of triangulated
categories. Suppose that $\Psi$ is conservative, i.e. $\Psi(A) \cong 0$ implies $A \cong 0$. Then
[...] The functor $\Psi$ reflects isomorphisms. -/
theorem lem_thick_conservative (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : F.kernel ≤ IsZero) : F.ReflectsIsomorphisms := by
  sorry

/-- **Lemma 2.2 (2)** (`lem:thick-good`): for an exact functor `F` which sends no nonzero object
to zero, the objects from which `F` is surjective on all morphisms form a thick subcategory, and
on these morphisms `F` is bijective.

Source statement: Define $\mathcal{A}_{\textrm{good}}$ to be the class of objects $B$ of
$\mathcal{A}$ such that the map $\operatorname{Hom}_{\mathcal{A}}(B, D) \to
\operatorname{Hom}_{\mathcal{S}}(\Psi B, \Psi D)$ is surjective for every object $D$ of
$\mathcal{A}$.  Then these maps are bijective for $B \in \mathcal{A}_{\textrm{good}}$.  Moreover,
$\mathcal{A}_{\textrm{good}}$ is a thick subcategory. -/
theorem lem_thick_good (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hF : F.kernel ≤ IsZero)
    (P : ObjectProperty C)
    (hP : ∀ M, P M ↔ ∀ N, Function.Surjective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) :
    (∀ M, P M → ∀ N, Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) ∧
      P.IsTriangulated ∧ P.IsStableUnderRetracts := by
  sorry

/-- **Lemma 2.2 (2)** (`lem:thick-good`), the dual claim: for an exact functor `F` which sends no
nonzero object to zero, the objects to which `F` is surjective on all morphisms form a thick
subcategory, and on these morphisms `F` is bijective.

Source statement: Dually, the objects $D$ such that this map is surjective for every $B$ form a
thick subcategory.  For such $D$, these maps are bijective. -/
theorem lem_thick_good_dual (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : F.kernel ≤ IsZero) (P : ObjectProperty C)
    (hP : ∀ N, P N ↔ ∀ M, Function.Surjective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) :
    (∀ N, P N → ∀ M, Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) ∧
      P.IsTriangulated ∧ P.IsStableUnderRetracts := by
  sorry

/-- **Lemma 2.2 (3)** (`lem:thick-full`): a full exact functor which sends no nonzero object to
zero is faithful, and its essential image is a triangulated subcategory.

Source statement: If $\Psi$ is full, then it is faithful and its essential image is a triangulated
subcategory of $\mathcal{S}$. -/
theorem lem_thick_full (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hF : F.kernel ≤ IsZero)
    [F.Full] : F.Faithful ∧ F.essImage.IsTriangulated := by
  sorry

end

/-! ### The functor on the Verdier quotient by the kernel -/

section

variable (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) {T : Set (Pts X)}
  (hT : IsClosed T)

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), first claim: the functor `Φ^T_f` sends
no nonzero object to zero.

Source statement: In the situation of Definition 2.12, $\Phi^T_f$ kills no nonzero object. -/
theorem lem_preliminaries_phi_conservative : (quotientPush f hX hf hT).kernel ≤ IsZero := by
  sorry

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), second claim: the functor `Φ^T_f`
reflects isomorphisms.

Source statement: Hence, it reflects isomorphisms. -/
theorem lem_preliminaries_phi_conservative_isomorphisms :
    (quotientPush f hX hf hT).ReflectsIsomorphisms := by
  sorry

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), third claim: the functor `Φ^T_f` is
fully faithful if it is full.

Source statement: Moreover, if it is full, then it is fully faithful. -/
theorem lem_preliminaries_phi_conservative_full [(quotientPush f hX hf hT).Full] :
    (quotientPush f hX hf hT).Faithful := by
  sorry

/-- **Theorem 1.4** (`thm:intro-cd2`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` whose fibres have dimension at most two.  Then `Φ^T_f` is an
equivalence for every closed subset `T` of `|X|`.  It is Theorem A.5. -/
theorem thm_intro_cd2 (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) :
    (quotientPush f hX hf hT).IsEquivalence := by
  sorry

/-- **Theorem A.5** (`thm:cd2-localization`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` whose fibres have dimension at most two.  Then the functor
`Φ^T_f : D^b_{coh,|f|⁻¹(T)}(Y)/ker(Rf_*) ⥤ D^b_{coh,T}(X)` is an equivalence for every closed
subset `T` of `|X|`.

Source statement: Suppose that $\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every
$x \in |X|$.  Then $\Phi^Z_f$ is an equivalence for every closed subset $Z \subseteq |X|$.

The space `Y` is Noetherian by the other hypotheses. -/
theorem thm_cd2_localization (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) :
    (quotientPush f hX hf hT).IsEquivalence := by
  sorry

/-- **Remark A.8** (`rem:cd2-shen-sun`), threefolds: let `f : Y ⟶ X` be a proper birational morphism
of integral Noetherian algebraic spaces with `dim Y ≤ 3` and `𝒪_X ≅ Rf_*𝒪_Y`.  Then `Φ^T_f` is an
equivalence for every closed subset `T` of `|X|`.

Source statement: "Let $f\colon Y \to X$ be a proper birational morphism of integral Noetherian
algebraic spaces with $\dim Y \leq 3$ and $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.  By
[Corollary A.7] and [Theorem A.5], $\Phi^Z_f$ is an equivalence for every closed subset
$Z \subseteq |X|$." -/
theorem rem_cd2_shen_sun_threefolds (h : IsBirationalHom f)
    (hXi : IsIntegralSpace B S hS X.1) (hYi : IsIntegralSpace B S hS Y.1)
    (hd : dimension B S hS Y.1 Y.2 ≤ 3) (hu : IsStructureUnitIso f) :
    (quotientPush f hX hf hT).IsEquivalence := by
  sorry

/-- **Remark A.8** (`rem:cd2-shen-sun`), resolutions of threefolds: let `h : V ⟶ W` be a proper
birational morphism from a reduced scheme to an integral Noetherian scheme of dimension at most
three, with `𝒪_W ≅ Rh_*𝒪_V`.  Then `Φ^Z_h` is an equivalence for every closed subset `Z` of `|W|`.

Source statement: "This applies to a resolution of singularities $f\colon Y \to X$ (see
[Corollary 11.16]) of a variety $X$ of dimension three over a field $k$ with
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$."

The source of a resolution of singularities is a regular scheme. -/
theorem rem_cd2_shen_sun_resolutions {V W : BigFppfOver B S hS} {h : V ⟶ W}
    (hb : IsBirationalHom (schemeSpaceMap h))
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj W)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj W)]
    [IsReduced ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)]
    (hd : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj W) ≤ 3)
    (hu : IsStructureUnitIso (schemeSpaceMap h)) {Z : Set (Pts (schemeSpace W))}
    (hZ : IsClosed Z) :
    ∃ (hW : IsNoetherianSpace (schemeSpace W)) (hp : IsProperHom (schemeSpaceMap h)),
      (quotientPush (schemeSpaceMap h) hW hp hZ).IsEquivalence := by
  sorry

end

/-! ### The derived pullback and truncations -/

section

attribute [-instance] modules_abelian

/-- **Reminder 6.2** (`remind:ascent-truncation`), flat representatives: an object of `D^{≤ m}(X)`
is represented by a complex of flat `𝒪_X`-modules concentrated in degrees at most `m`.

Source statement: The objects of $D^{\leq m}(X)$ are represented by complexes of flat
$\mathcal{O}_X$-modules concentrated in degrees $\leq m$. -/
theorem remind_ascent_truncation (E : D B S hS X) (m : ℤ) (hE : E.IsLE m) :
    ∃ K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ,
      (∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
        (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) ∧
      K.IsStrictlyLE m ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), the termwise computation: on a complex of flat
modules concentrated in degrees at most `m`, the canonical morphism from `Lf^*` to the termwise
pullback is an isomorphism.

Source statement: On a bounded above complex of flat modules, $\mathbf{L}f^\ast$ is computed
termwise. -/
theorem remind_ascent_truncation_termwise (f : Y ⟶ X)
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) (m : ℤ)
    [K.IsStrictlyLE m]
    (hK : ∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) :
    IsIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), the bound: `Lf^*` maps `D^{≤ m}(X)` into `D^{≤
m}(Y)`.

Source statement: As $f^\ast$ is right exact, it follows that $\mathbf{L}f^\ast$ maps $D^{\leq
m}(X)$ into $D^{\leq m}(Y)$. -/
theorem remind_ascent_truncation_bound (f : Y ⟶ X) {E : D B S hS X} {m : ℤ} (hE : E.IsLE m) :
    ((pull f).obj E).IsLE m := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), the top cohomology: the canonical morphism
`H^m(Lf^*E) ⟶ f^*H^m(E)` is an isomorphism for `E` in `D^{≤ m}(X)`.

Source statement: [...] for $E \in D^{\leq m}(X)$, there exist natural isomorphisms
$\mathcal{H}^m(\mathbf{L}f^\ast E) \cong f^\ast\mathcal{H}^m(E)$. -/
theorem remind_ascent_truncation_top_cohomology (f : Y ⟶ X) (E : D B S hS X) (m : ℤ)
    (hE : E.IsLE m) : IsIso (homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE) := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), naturality: the morphism `H^m(Lf^*E) ⟶
f^*H^m(E)` is compatible with the morphisms of `D^{≤ m}(X)`.

Source statement: [...] there exist natural isomorphisms $\mathcal{H}^m(\mathbf{L}f^\ast E) \cong
f^\ast\mathcal{H}^m(E)$. -/
theorem remind_ascent_truncation_naturality (f : Y ⟶ X) {E E' : D B S hS X} (φ : E ⟶ E') (m : ℤ)
    (hE : E.IsLE m) (hE' : E'.IsLE m) :
    (DerivedCategory.homologyFunctor _ m).map ((pull f).map φ) ≫
        homologySmallEtaleDerivedModulePullbackTopDegreeMap f E' m hE' =
      homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE ≫
        (modulePullback B S hS f).map ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) m).map φ) := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), adjoint composites: for `g : f^*F ⟶ G`, the
composites `Lf^*F ⟶ f^*F ⟶ G` and `F ⟶ f_*G ⟶ Rf_*G` correspond to each other under the adjunction
of `Lf^*` and `Rf_*`.

Source statement: Then the two composites $\mathbf{L}f^\ast\mathcal{F} \to f^\ast\mathcal{F}
\xrightarrow{g} \mathcal{G}$ and $\mathcal{F} \to f_\ast\mathcal{G} \to
\mathbf{R}f_\ast\mathcal{G}$ correspond to each other under the adjunction between
$\mathbf{L}f^\ast$ and $\mathbf{R}f_\ast$. -/
theorem remind_ascent_truncation_adjoint (f : Y ⟶ X)
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
    (g : (modulePullback B S hS f).obj F ⟶ G) :
    (pullPushAdj f).homEquiv ((DerivedCategory.singleFunctor _ 0).obj F)
        ((DerivedCategory.singleFunctor _ 0).obj G)
        (smallEtaleDerivedToOrdinaryPullbackSingle f F 0 ≫
          (DerivedCategory.singleFunctor _ 0).map g) =
      (DerivedCategory.singleFunctor _ 0).map
          ((modulePullbackAdjunction B S hS f).homEquiv F G g) ≫
        (modulePushforwardSingleToDerived B S hS f).app G := by
  sorry

section FlatBaseChange

variable {X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (1), the first assertion: the base change
morphism `β_E : Lg^* Rf_* E ⟶ Rp_* Lq^* E` is natural in `E ∈ D(Y)`.  The morphism is AxiomMath's
`smallEtaleDerivedModuleBaseChangeMap`, the adjoint of the composite of the comparison
`Lp^* Lg^* ≅ Lq^* Lf^*` and `Lq^*` of the counit of `f`
(`smallEtaleDerivedModuleBaseChangeMap_adjoint`).  No condition on `f` and `g` is needed.

Source statement: "The morphisms $\beta_E$ are natural in $E \in D(Y)$." -/
theorem lem_preliminaries_flat_base_change_iso_naturality (f : Y ⟶ X) (g : X' ⟶ X)
    {E E' : D B S hS Y} (a : E ⟶ E') :
    (pull g).map ((push f).map a) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition E' =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition E ≫
        (push (pullback.snd f g)).map ((pull (pullback.fst f g)).map a) := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (1), the second assertion: if `f` is
quasi-compact and quasi-separated and `f` or `g` is flat, then the base change morphism
`β_E : Lg^* Rf_* E ⟶ Rp_* Lq^* E` is an isomorphism for `E ∈ D_qc(Y)` ([Stacks, Tag 08IR],
AxiomMath's `isIso_smallEtaleDerivedBaseChangeMap_of_isFlat` and
`isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`).

Source statement: "Moreover, $\beta_E$ is an isomorphism for every
$E \in D_{\operatorname{qc}}(Y)$." -/
theorem lem_preliminaries_flat_base_change_iso (f : Y ⟶ X) (g : X' ⟶ X)
    (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) (h : IsFlatHom f ∨ IsFlatHom g) {E : D B S hS Y}
    (hE : Dqc Y E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
      pullback.condition E) := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (2): for the units `η` of `f` and `η'` of
`p`, and the isomorphism `c_M : Lp^* Lg^* M ≅ Lq^* Lf^* M`, the composite of `Lg^*(η_M)` and
`β_{Lf^* M}` is that of `η'_{Lg^* M}` and `Rp_*(c_M)`.  No condition on `f` and `g` is needed.

Source statement: "Denote by $\eta$ and $\eta^\prime$ the units of the adjunctions for $f$ and $p$.
For every $M \in D(X)$, we have \begin{displaymath}
\beta_{\mathbf{L}f^\ast M} \circ \mathbf{L}g^\ast(\eta_M) =
\mathbf{R}p_\ast(c_M) \circ \eta^\prime_{\mathbf{L}g^\ast M}. \end{displaymath}" -/
theorem lem_preliminaries_flat_base_change_unit (f : Y ⟶ X) (g : X' ⟶ X) (M : D B S hS X) :
    (pull g).map ((pullPushAdj f).unit.app M) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition ((pull f).obj M) =
      (pullPushAdj (pullback.snd f g)).unit.app ((pull g).obj M) ≫
        (push (pullback.snd f g)).map
          (((smallEtaleDerivedModulePullbackCompIso B S hS (pullback.snd f g) g).hom ≫
            (smallEtaleDerivedModulePullbackSquareIso B S hS f g (pullback.snd f g)
              (pullback.fst f g) pullback.condition).inv).app M) := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (2), the last assertion: the unit
`𝒪_{X'} ⟶ Rp_* 𝒪_{Y ×_X X'}` is the composite of `Lg^*` of the unit `𝒪_X ⟶ Rf_* 𝒪_Y` with
`β_{𝒪_Y}`, where `Lg^* 𝒪_X` and `Lq^* 𝒪_Y` are identified with the structure sheaves.

Source statement: "In particular, the unit
$\mathcal{O}_{X^\prime} \to \mathbf{R}p_\ast\mathcal{O}_{Y \times_X X^\prime}$ of $p$ is the
composite of $\mathbf{L}g^\ast(\eta_{\mathcal{O}_X})$ with $\beta_{\mathcal{O}_Y}$." -/
theorem lem_preliminaries_flat_base_change_unit_structure_sheaves (f : Y ⟶ X) (g : X' ⟶ X) :
    structureUnit (pullback.snd f g) =
      (pullStructureIso g).inv ≫ (pull g).map (structureUnit f) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition (structureObj Y) ≫
        (push (pullback.snd f g)).map (pullStructureIso (pullback.fst f g)).hom := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (3), the first assertion: the projection
`p : Y ×_X X' ⟶ X'` is a proper morphism of Noetherian algebraic spaces if `f` is proper and `X'` is
Noetherian.  That `X` and `Y` are Noetherian and that `g` is flat is not needed.

Source statement: "Suppose that $f$ is a proper morphism of Noetherian algebraic spaces, $X^\prime$
is a Noetherian algebraic space, and $g$ is flat. Then $p$ is a proper morphism of Noetherian
algebraic spaces." -/
theorem lem_preliminaries_flat_base_change_proper {f : Y ⟶ X} {g : X' ⟶ X} (hf : IsProperHom f)
    (hX' : IsNoetherianSpace X') :
    IsProperHom (pullback.snd f g) ∧ IsNoetherianSpace (pullback f g) := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (3), the second assertion: if `f` is
proper with `𝒪_X ≅ Rf_* 𝒪_Y` and `g` is flat, then `p : Y ×_X X' ⟶ X'` satisfies
`𝒪_{X'} ≅ Rp_* 𝒪_{Y ×_X X'}`.

Source statement: "Moreover, if $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$,
then $p$ satisfies
$\mathcal{O}_{X^\prime} \cong \mathbf{R}p_\ast\mathcal{O}_{Y \times_X X^\prime}$." -/
theorem lem_preliminaries_flat_base_change_proper_unit {f : Y ⟶ X} {g : X' ⟶ X}
    (h : IsStructureUnitIso f) (hf : IsProperHom f)
    (hg : IsFlatHom g) : IsStructureUnitIso (pullback.snd f g) := by
  sorry

end FlatBaseChange

section StrictHenselization

open IsLocalRing

universe v

/-- **Lemma 2.17** (`lem:sh-completion`), (1), the first two assertions: let `A` be a strict
henselization of a Noetherian local ring `R` with residue field `K`.

Source statement: "The ring $R^{\textrm{sh}}$ is a Noetherian local ring with maximal ideal
$\mathfrak{m}R^{\textrm{sh}}$ and residue field $k^s$. Moreover, $R \to R^{\textrm{sh}}$ is
faithfully flat and $\dim R^{\textrm{sh}} = \dim R$." -/
theorem lem_sh_completion_basic
    {R : Type*} {A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] {K : Type*} [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    IsNoetherianRing A ∧ (maximalIdeal R).map (algebraMap R A) = maximalIdeal A ∧
      (∃ e : K ≃+* ResidueField A, ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
        residue A (algebraMap R A r)) ∧
      (algebraMap R A).FaithfullyFlat ∧ ringKrullDim A = ringKrullDim R := by
  sorry

/-- **Lemma 2.17** (`lem:sh-completion`), (1), the third assertion: let `A` be a strict
henselization of a henselian local ring `R` with residue field `K`. For every finite extension `L`
of the residue field of `R` in `K`, which is separable since `K` is, there is a finite étale local
`R`-algebra `F L` with residue field `L`; for `L ⊆ L'` there is an étale homomorphism `F L ⟶ F L'`
over `R` which induces the inclusion `L ⊆ L'` on the residue fields, functorially; and `A` is the
union of the images of injective homomorphisms `F L ⟶ A` compatible with these. The finite
extensions `L` are a directed set, so that `A` is the filtered colimit of the algebras `F L`. The
ring `R` need not be Noetherian.

Source statement: "If $R$ is henselian, then $R^{\textrm{sh}}$ is the filtered colimit of finite
\'{e}tale local $R$-algebras $R(k^\prime)$ with residue field $k^\prime$ and \'{e}tale transition
maps. This colimit is indexed by the finite separable extensions
$k \subseteq k^\prime \subseteq k^s$." -/
theorem lem_sh_completion_basic_colimit {R K : Type u} {A : Type v} [CommRing R]
    [HenselianLocalRing R] [CommRing A] [IsLocalRing A] [Algebra R A] [Field K]
    [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    ∃ (F : ∀ L, FiniteEtaleLocalResidueLift.{u, u, u} R R K (RingEquiv.refl _) L)
      (map : ∀ {L L'}, L ≤ L' → F L →ₐ[R] F L') (ι : ∀ L, F L →ₐ[R] A),
      (∀ L L' (h : L ≤ L'), (map h).toRingHom.Etale) ∧
      (∀ L L' (h : L ≤ L') a, residue _ (map h a) = FiniteEtaleLocalResidueLift.residueMap
        (F L) (F L') (IntermediateField.inclusion h) (residue _ a)) ∧
      (∀ L, map (le_refl L) = AlgHom.id R (F L)) ∧
      (∀ L₁ L₂ L₃ (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃),
        (map h₂₃).comp (map h₁₂) = map (h₁₂.trans h₂₃)) ∧
      (∀ L L' (h : L ≤ L') a, ι L' (map h a) = ι L a) ∧
      (∀ L, Function.Injective (ι L)) ∧ ∀ x, ∃ L a, ι L a = x := by
  sorry

/-- **Lemma 2.17** (`lem:sh-completion`), (2), the isomorphism: let `A` be a strict henselization of
`R` and `A'` one of the completion of `R`, with respect to the same extension `K` of the residue
field, and let identifications `e` and `e'` of `K` with their residue fields be given. The canonical
homomorphism `ψ : A ⟶ A'`, that is, the only local homomorphism over `R` which is the identity of
`K` on the residue fields, induces an isomorphism of the completions.

Source statement: "The canonical maps induce an isomorphism
$\widehat{R^{\textrm{sh}}} \cong \widehat{(\widehat{R})^{\textrm{sh}}}$. Here the strict
Henselization of $\widehat{R}$ is taken with respect to the same $k \subseteq k^s$."

This is [Stacks, Tag 06LJ].  AxiomMath's
`isNoetherianRing_iff_henselizations_and_completion_properties`, with the same tag, compares the
completion of `R^{sh}` with that of a tensor product; here the isomorphism is the one induced by the
canonical homomorphism, by flatness and the bijection on residue fields. -/
theorem lem_sh_completion_iso
    {R : Type*} {A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] {K : Type*} [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A]
    {A' : Type*} [CommRing A'] [IsLocalRing A']
    [Algebra (AdicCompletion (maximalIdeal R) R) A']
    [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A']
    (hK : ∀ x, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K
      (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) x) =
        algebraMap (ResidueField R) K x)
    (e : K ≃+* ResidueField A) (he : ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
      residue A (algebraMap R A r))
    (e' : K ≃+* ResidueField A')
    (he' : ∀ r, e' (algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K (residue _ r)) =
      residue A' (algebraMap _ A' r)) :
    ∃! ψ : A →+* A', IsLocalHom ψ ∧
      ψ.comp (algebraMap R A) = (algebraMap _ A').comp
        (algebraMap R (AdicCompletion (maximalIdeal R) R)) ∧
      (∀ a, residue A' (ψ a) = e' (e.symm (residue A a))) ∧
      ∃ E : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A',
        ∀ a, E (algebraMap A _ a) = algebraMap A' _ (ψ a) := by
  sorry

/-- **Lemma 2.17** (`lem:sh-completion`), (2), the properties of the completion of the strict
henselization `A` of `R`.

Source statement: "This ring is a complete Noetherian local ring of dimension $\dim R$ with maximal
ideal $\mathfrak{m}\widehat{R^{\textrm{sh}}}$ and residue field $k^s$. Moreover, it is flat over
$R$." -/
theorem lem_sh_completion_iso_properties
    (R : Type*) (A : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] (K : Type*) [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    ∃ _ : IsLocalRing (AdicCompletion (maximalIdeal A) A),
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim R ∧
      (maximalIdeal R).map ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
        (algebraMap R A)) = maximalIdeal (AdicCompletion (maximalIdeal A) A) ∧
      (∃ e : K ≃+* ResidueField (AdicCompletion (maximalIdeal A) A),
        ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
          residue _ (algebraMap A _ (algebraMap R A r))) ∧
      ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp (algebraMap R A)).Flat := by
  sorry

end StrictHenselization

section EtaleLocalRing

open IsLocalRing

universe v w

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the first assertion: let `a : U ⟶ X`
be an étale morphism from a scheme to an algebraic space, `u` a point of `U`, and `x` a geometric
point of `X` over the image of `u`. For every separable closure `k` of `κ(u)`, the étale local ring
`𝒪_{X,x}` is a strict henselization of `𝒪_{U,u}` with residue field `k`, by the canonical
homomorphism, which sends the germ of a section of `𝒪_U` to its germ at `x`.

Source statement: "There exists an isomorphism
$\mathcal{O}_{X,\overline{x}} \cong \mathcal{O}_{U,u}^{\textrm{sh}}$. Here the strict Henselization
is taken with respect to a separable closure $k$ of $\kappa(u)$." -/
theorem lem_preliminaries_etale_local_ring_sh
    {U : BigFppfOver B S hS} {a : yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the second assertion: in the
situation of `exists_isHenselization_etaleLocalRing`, if `X` is Noetherian, then `𝒪_{X,x}` is a
Noetherian local ring (`instIsLocalRingEtaleLocalRing`) of the dimension of `𝒪_{U,u}`, and its
residue field is isomorphic to `k` over `κ(u)`.  This is Lemma 2.17 (1), that is, Stacks Tags 06LJ
and 06LK.

Source statement: "In particular, $\mathcal{O}_{X,\overline{x}}$ is a Noetherian local ring of
dimension $\dim \mathcal{O}_{U,u}$, and its residue field is isomorphic to $k$." -/
theorem lem_preliminaries_etale_local_ring_sh_dimension
    {U : BigFppfOver B S hS} {a : yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    (hX : IsNoetherianSpace X) :
    IsNoetherianRing (etaleLocalRing B S hS X.1 x) ∧
      ringKrullDim (etaleLocalRing B S hS X.1 x) =
        ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
      ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
          etaleLocalRing B S hS X.1 x, IsCanonicalStalkHom ha x φ ∧
        ∃ e : k ≃+* ResidueField (etaleLocalRing B S hS X.1 x),
          ∀ r, e (algebraMap _ k (residue _ r)) = residue _ (φ r) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the third assertion: in the
situation of `exists_isHenselization_etaleLocalRing`, the canonical homomorphism `𝒪_{U,u} ⟶ 𝒪_{X,x}`
is local and faithfully flat, and the maximal ideal of `𝒪_{U,u}` generates that of `𝒪_{X,x}`. This
is Lemma 2.17 (1), that is, Stacks Tag 07QM.

Source statement: "Moreover, $\mathcal{O}_{U,u} \to \mathcal{O}_{X,\overline{x}}$ is a faithfully
flat local homomorphism which maps the maximal ideal to a set of generators of the maximal
ideal." -/
theorem lem_preliminaries_etale_local_ring_sh_homomorphism
    {U : BigFppfOver B S hS} {a : yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) ∧
        φ.FaithfullyFlat ∧ IsLocalHom φ ∧
        (maximalIdeal _).map φ = maximalIdeal (etaleLocalRing B S hS X.1 x) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the fourth assertion: let `X` be an
algebraic space over `ℚ` (`IsOverRat`), `U ⟶ X` a morphism from a scheme and `u` a point of `U`.
Then every separable closure `k` of `κ(u)` is algebraically closed.

Source statement: "If $X$ is over $\mathbb{Q}$, then $k$ is algebraically closed."

It holds for every morphism `U ⟶ X`, étale or not. -/
theorem lem_preliminaries_etale_local_ring_sh_characteristic_zero
    {U : BigFppfOver B S hS} {u : (BigFppfOver.toScheme B S hS).obj U}
    (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    (hX : IsOverRat X) (a : yonedaSpace B S hS U ⟶ X) :
    IsAlgClosed k := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the last assertion: let `X` be a
scheme, that is, let `a : U ⟶ X` be an isomorphism from a scheme, let `u` be a point of `U`, `x` a
geometric point of `X` over `u`, and `k` a separable closure of `κ(u)`. Then `a` is étale, and the
canonical homomorphism `𝒪_{U,u} ⟶ 𝒪_{X,x}` is a strict henselization with residue field `k`; it is
local and faithfully flat, and the maximal ideal of `𝒪_{U,u}` generates that of `𝒪_{X,x}`. If `X` is
Noetherian, then `𝒪_{X,x}` is a Noetherian local ring of the dimension of `𝒪_{U,u}`, with residue
field `k`.

Source statement: "Finally, if $X$ is a scheme, this applies to $U = X$ and $\mathcal{O}_{X,x}$." -/
theorem lem_preliminaries_etale_local_ring_sh_schemes
    {U : BigFppfOver B S hS} {a : yonedaSpace B S hS U ⟶ X}
    {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [IsIso a]
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) :
    ∃ ha : Space.IsEtale B S hS a.hom,
    (∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) ∧
        φ.FaithfullyFlat ∧ IsLocalHom φ ∧
        (maximalIdeal _).map φ = maximalIdeal (etaleLocalRing B S hS X.1 x)) ∧
    (IsNoetherianSpace X → IsNoetherianRing (etaleLocalRing B S hS X.1 x) ∧
      ringKrullDim (etaleLocalRing B S hS X.1 x) =
        ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
      ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
          etaleLocalRing B S hS X.1 x, IsCanonicalStalkHom ha x φ ∧
        ∃ e : k ≃+* ResidueField (etaleLocalRing B S hS X.1 x),
          ∀ r, e (algebraMap _ k (residue _ r)) = residue _ (φ r)) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2), the morphism `c`: let `a : U ⟶ X` be
an étale morphism from a scheme, `u` a point of `U`, `x` a geometric point of `X` over the image of
`u`, and `k` a separable closure of `κ(u)`. The canonical morphism `c : Spec 𝒪_{X,x} ⟶ X` is the
composite of `Spec 𝒪_{X,x} ⟶ Spec 𝒪_{U,u} ⟶ U` and `a`, where the first morphism is that of the
canonical homomorphism `φ : 𝒪_{U,u} ⟶ 𝒪_{X,x}`, a strict henselization with residue field `k`. The
isomorphism `e` identifies `𝒪_{X,x}` with the ring whose spectrum is the source of `c`, a ring in
the universe of the schemes. In particular `c` does not depend on `U` and `u`.

Source statement: "Denote by $c\colon \operatorname{Spec}(\mathcal{O}_{X,\overline{x}}) \to X$ the
composite of the isomorphism of [(1)] with the morphisms
$$\operatorname{Spec}(\mathcal{O}_{U,u}^{\textrm{sh}}) \to \operatorname{Spec}(\mathcal{O}_{U,u})
\to U \xrightarrow{a} X.$$" -/
theorem lem_preliminaries_etale_local_ring_flat_construction {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+* etaleLocalRing B S hS X.1 x)
      (e : etaleLocalRing B S hS X.1 x ≃+* strictHenselizationRing X x)
      (j : strictHenselizationObj X.2 x ⟶ U),
      IsCanonicalStalkHom ha x φ ∧
      (letI := φ.toAlgebra
       IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
        (etaleLocalRing B S hS X.1 x)) ∧
      (BigFppfOver.toScheme B S hS).map j = Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ)) ≫
        ((BigFppfOver.toScheme B S hS).obj U).fromSpecStalk u ∧
      strictHenselizationSpaceHom X x = (ObjectProperty.homMk (yoneda.map j) :
        strictHenselizationSpace X x ⟶ yonedaSpace B S hS U) ≫ a := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2): the canonical morphism
`c : Spec 𝒪_{X,x} ⟶ X` is flat and maps the closed point to the image of the geometric point `x`.

Source statement: "Then $c$ is flat and maps the closed point to $x$." -/
theorem lem_preliminaries_etale_local_ring_flat (x : GeometricPoint B S hS X.1) :
    IsFlatHom (strictHenselizationSpaceHom X x) ∧
      ptsMap (strictHenselizationSpaceHom X x) (strictHenselizationClosedPoint X.2 x) =
        x.image := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2), for a scheme `T` and a point `p`:
the canonical morphism `Spec 𝒪_{T,p} ⟶ T` is flat and maps the closed point to `p`.

Source statement: "If $X$ is a scheme, the same holds for the canonical morphism
$\operatorname{Spec}(\mathcal{O}_{X,x}) \to X$." -/
theorem lem_preliminaries_etale_local_ring_flat_schemes (T : BigFppfOver B S hS)
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsFlatHom (stalkHom T p) ∧
      ptsMap (stalkHom T p) (stalkClosedPoint p) = (pointsEquivScheme B S hS T).symm p := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (3): let `F` be a quasi-coherent
`𝒪_X`-module, `x` a geometric point of `X` and `c : Spec 𝒪_{X,x} ⟶ X` the canonical morphism. The
sections of `c^*F` over `Spec 𝒪_{X,x}` are the stalk of `F` at `x`: there are an isomorphism of the
ring of functions on `Spec 𝒪_{X,x}` with `𝒪_{X,x}` and an additive isomorphism of the sections with
the stalk which is semilinear along it.

Source statement: "For a quasi-coherent $\mathcal{O}_X$-module $\mathcal{F}$, we have
$\Gamma(\operatorname{Spec}(\mathcal{O}_{X,\overline{x}}), c^\ast\mathcal{F}) \cong
\mathcal{F}_{\overline{x}}$."

For an affine étale neighborhood `Spec B` of `x` and `M = F(Spec B)`, both sides are
`M ⊗_B 𝒪_{X,x}`: the stalk by [Stacks, Tag 05VP]
(`AlgebraicGeometry.Space.geometricModuleStalkTensorEquiv`), the sections because `c` factors
through `Spec B`
(`AlgebraicGeometry.Space.isCartesianOnAffineChartDiagrams_of_isQuasicoherentOnSite`). -/
theorem lem_preliminaries_etale_local_ring_stalk (x : GeometricPoint B S hS X.1)
    (F : Space.Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    ∃ (σ : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
          (strictHenselizationSpace X x).1 (strictHenselizationSpace X x).2).O)).obj.obj
            (.op (idChart B S hS (strictHenselizationObj X.2 x))) ≃+* etaleLocalRing B S hS X.1 x)
      (e : ((modulePullback B S hS (strictHenselizationSpaceHom X x)).obj F).val.obj
          (.op (idChart B S hS (strictHenselizationObj X.2 x))) ≃+
        geometricModuleStalk B S hS X x F), ∀ r m, e (r • m) = σ r • e m := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (4): let `E` be an object of `D_qc(X)`
and `T` a set of points of `X`, closed or not. The following are equivalent: `E` is supported in
`T`; the stalks of all cohomology sheaves of `E` vanish at every geometric point over a point
outside `T`; they vanish at one geometric point over each such point; the pullback of `E` along the
canonical morphism `Spec 𝒪_{X,x} ⟶ X` is zero for every such geometric point `x`; it is zero for one
geometric point over each such point.

Source statement: "Let $T \subseteq |X|$ be a closed subset and $E \in D_{\operatorname{qc}}(X)$.
Then $E$ is supported in $T$ if, and only if, the following condition holds: for every point
$x^\prime \in |X| \setminus T$ and one, equivalently every, geometric point $\overline{x}^\prime$
lying over $x^\prime$, the stalks $\mathcal{H}^i(E)_{\overline{x}^\prime}$ vanish for all $i$. This
holds if, and only if, for all these $x^\prime$, the pullback of $E$ along the morphism $c$ of [(2)]
for $\overline{x}^\prime$ is zero." -/
theorem lem_preliminaries_etale_local_ring_support
    {E : D B S hS X} (hE : Dqc X E) (T : Set (Pts X)) :
    List.TFAE [supp X E ⊆ T,
      ∀ x : GeometricPoint B S hS X.1, x.image ∉ T → ∀ i : ℤ,
        Limits.IsZero (geometricModuleStalk B S hS X x
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)),
      ∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧ ∀ i : ℤ,
        Limits.IsZero (geometricModuleStalk B S hS X x
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)),
      ∀ x : GeometricPoint B S hS X.1, x.image ∉ T →
        Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E),
      ∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧
        Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E)] := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the isomorphism: let `a : U ⟶ X` be
an étale morphism from a scheme to a Noetherian algebraic space, `u` a point of `U`, `x` a geometric
point of `X` over the image of `u`, and `k` a separable closure of `κ(u)`. The ring `𝒪_{U,u}` is
Noetherian, and the canonical homomorphism `φ : 𝒪_{U,u} ⟶ 𝒪_{X,x}` is a strict henselization with
residue field `k` with the following property. Let `T` be a strict henselization of the
completion of `𝒪_{U,u}` with respect to the same `κ(u) ⊆ k`. Then the completions of `𝒪_{X,x}` and
`T` are isomorphic over `𝒪_{U,u}`.

Source statement: "There exists an isomorphism $\widehat{\mathcal{O}_{X,\overline{x}}} \cong
\widehat{(\widehat{\mathcal{O}_{U,u}})^{\textrm{sh}}}$." -/
theorem lem_preliminaries_etale_local_ring_completion
    {U : BigFppfOver B S hS} {a : yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image)
    (hX : IsNoetherianSpace X) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x)
      (_ : IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)),
      letI := φ.toAlgebra
      letI R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
      IsCanonicalStalkHom ha x φ ∧ IsHenselization R k (etaleLocalRing B S hS X.1 x) ∧
      ∀ (T : Type w) [CommRing T] [IsLocalRing T] [Algebra (AdicCompletion (maximalIdeal R) R) T]
        [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) k]
        [IsHenselization (AdicCompletion (maximalIdeal R) R) k T],
        (∀ z, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) k
          (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) z) =
            algebraMap (ResidueField R) k z) →
        ∃ E : AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
            (etaleLocalRing B S hS X.1 x) ≃+* AdicCompletion (maximalIdeal T) T,
          ∀ r : R, E (algebraMap _ _ (φ r)) =
            algebraMap T _
              (algebraMap _ T (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the second and third assertions: in
the situation of `exists_adicCompletion_etaleLocalRing_ringEquiv`, the completion of `𝒪_{X,x}` is a
complete Noetherian local ring of the dimension of `𝒪_{U,u}` with residue field `k`, and the
canonical homomorphism from `𝒪_{U,u}` is flat and local, and the maximal ideal of `𝒪_{U,u}`
generates that of the completion.

Source statement: "This ring is a complete Noetherian local ring of dimension $\dim
\mathcal{O}_{U,u}$, and its residue field is a separable closure of $\kappa(u)$. Moreover, the
canonical homomorphism $\mathcal{O}_{U,u} \to \widehat{\mathcal{O}_{X,\overline{x}}}$ is a flat
local homomorphism which maps the maximal ideal to a set of generators of the maximal ideal." -/
theorem lem_preliminaries_etale_local_ring_completion_properties
    {U : BigFppfOver B S hS} {a : yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image)
    (hX : IsNoetherianSpace X) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x)
      (_ : IsLocalRing (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
        (etaleLocalRing B S hS X.1 x))),
      letI := φ.toAlgebra
      letI R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
      letI A := etaleLocalRing B S hS X.1 x
      letI c := (algebraMap A (AdicCompletion (maximalIdeal A) A)).comp φ
      IsCanonicalStalkHom ha x φ ∧ IsHenselization R k A ∧
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim R ∧
      (∃ e : k ≃+* ResidueField (AdicCompletion (maximalIdeal A) A),
        ∀ r, e (algebraMap (ResidueField R) k (residue R r)) = residue _ (c r)) ∧
      c.Flat ∧ IsLocalHom c ∧
      (maximalIdeal R).map c = maximalIdeal (AdicCompletion (maximalIdeal A) A) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the last assertion: the completions
of the étale local rings of an algebraic space at two geometric points over the same point are
isomorphic.  The space need not be Noetherian.

Source statement: "This ring depends only on $x$ up to isomorphism." -/
theorem lem_preliminaries_etale_local_ring_completion_uniqueness
    {x x' : GeometricPoint B S hS X.1} (h : x.image = x'.image) :
    Nonempty (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
      (etaleLocalRing B S hS X.1 x) ≃+*
        AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x'))
          (etaleLocalRing B S hS X.1 x')) := by
  sorry

end EtaleLocalRing

section Mates

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'} {H : C ⥤ C'} {K : D ⥤ D'}

/-- **Lemma 2.3** (`lem:preliminaries-mates`), (1): the adjoints
`β_B : H(G(B)) ⟶ G'(K(B))` of the morphisms `K(ε_B) ∘ α_{G(B)}` form a natural transformation, the
mate of `α`.

Source statement: "The morphisms $\beta_B$ form a natural transformation
$\beta\colon H \circ G \to G^\prime \circ K$." -/
theorem lem_preliminaries_mates_natural (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) :
    ∃! β : G ⋙ H ⟶ K ⋙ G', ∀ B : D,
      β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)) := by
  sorry

/-- **Lemma 2.3** (`lem:preliminaries-mates`), (2): the counits and the mate `β` of `α`, the natural
transformation of `lem_preliminaries_mates_natural`.

Source statement: "For every object $B$ of $\mathcal{D}$, we have
$$\epsilon^\prime_{K(B)} \circ F^\prime(\beta_B) = K(\epsilon_B) \circ \alpha_{G(B)}.$$" -/
theorem lem_preliminaries_mates_counit (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) {β : G ⋙ H ⟶ K ⋙ G'}
    (hβ : ∀ B, β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)))
    (B : D) :
    F'.map (β.app B) ≫ adj'.counit.app (K.obj B) =
      α.app (G.obj B) ≫ K.map (adj.counit.app B) := by
  sorry

/-- **Lemma 2.3** (`lem:preliminaries-mates`), (3): the units and the mate `β` of `α`.

Source statement: "For every object $A$ of $\mathcal{C}$, we have
$$\beta_{F(A)} \circ H(\eta_A) = G^\prime(\alpha_A) \circ \eta^\prime_{H(A)}.$$" -/
theorem lem_preliminaries_mates_unit (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) {β : G ⋙ H ⟶ K ⋙ G'}
    (hβ : ∀ B, β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)))
    (A : C) :
    H.map (adj.unit.app A) ≫ β.app (F.obj A) =
      adj'.unit.app (H.obj A) ≫ G'.map (α.app A) := by
  sorry

/-- **Lemma 2.3** (`lem:preliminaries-mates`), (4): if `H` and `K` are equivalences, then the mate
of an isomorphism is an isomorphism.

Source statement: "If $H$ and $K$ are equivalences and $\alpha$ is an isomorphism, then $\beta$ is
an isomorphism." -/
theorem lem_preliminaries_mates_equivalence (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) {β : G ⋙ H ⟶ K ⋙ G'}
    (hβ : ∀ B, β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)))
    [H.IsEquivalence] [K.IsEquivalence] [IsIso α] : IsIso β := by
  sorry

end Mates

section EtaleLocality

universe v

variable {ι : Type v} {U : ι → AlgebraicSpaces B S hS} {φ : ∀ i, U i ⟶ X}

/-- **Lemma 2.4** (`lem:sites-local`), (1), objects: an object of `D(X)` is zero if its restrictions
along étale morphisms that cover `|X|` are zero.

Source statement: "If an object $E$ of $D(X)$ satisfies $E|_{U_i} = 0$ for all $i$, then $E$ is
zero." -/
theorem lem_sites_local_zero_objects (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) (E : D B S hS X)
    (h : ∀ i, IsZero ((pull (φ i)).obj E)) : IsZero E := by
  sorry

/-- **Lemma 2.4** (`lem:sites-local`), (1), morphisms: a morphism of `D(X)` is an isomorphism if its
restrictions along étale morphisms that cover `|X|` are isomorphisms.

Source statement: "If a morphism of $D(X)$ restricts to an isomorphism on every $U_i$, then it is an
isomorphism." -/
theorem lem_sites_local_zero_morphisms (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {E F : D B S hS X} (f : E ⟶ F)
    (h : ∀ i, IsIso ((pull (φ i)).map f)) : IsIso f := by
  sorry

/-- **Lemma 2.4** (`lem:sites-local`), (1): for étale morphisms `U i ⟶ X` that cover `|X|`, an
object `E` of `D(X)` lies in `D_qc(X)`, in `D^{≤n}(X)`, in `D^{≥n}(X)` if and only if every
`E|_{U i}` lies in the corresponding subcategory.

Source statement: "An object $E$ of $D(X)$ lies in $D_{\operatorname{qc}}(X)$ (resp.\
$D^{\leq n}(X)$, $D^{\geq n}(X)$) if, and only if, every $E|_{U_i}$ lies in the corresponding
subcategory of $D(U_i)$." -/
theorem lem_sites_local_zero (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) (E : D B S hS X) (n : ℤ) :
    (Dqc X E ↔ ∀ i, Dqc (U i) ((pull (φ i)).obj E)) ∧
      (E.IsLE n ↔ ∀ i, ((pull (φ i)).obj E).IsLE n) ∧
      (E.IsGE n ↔ ∀ i, ((pull (φ i)).obj E).IsGE n) := by
  sorry

/-- **Lemma 2.4** (`lem:sites-local`), (2): for étale morphisms `U i ⟶ X` that cover `|X|` and `X`
locally Noetherian, an object `E` of `D_qc(X)` has coherent cohomology sheaves if and only if every
`E|_{U i}` does.

Source statement: "If $X$ is locally Noetherian, then an object $E$ of $D_{\operatorname{qc}}(X)$
has coherent cohomology sheaves if, and only if, every $E|_{U_i}$ does." -/
theorem lem_sites_local_coherent
    (hX : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {E : D B S hS X} (hE : Dqc X E) :
    (∀ n, coh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E)) ↔
      ∀ i n, coh (U i) ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS (U i).1 (U i).2) n).obj ((pull (φ i)).obj E)) := by
  sorry

/-- **Lemma 2.4** (`lem:sites-local`), (3): for étale morphisms `φ i : U i ⟶ X` that cover `|X|` and
a closed subset `T` of `|X|`, an object `E` of `D(X)` is supported in `T` if and only if every
`E|_{U i}` is supported in `|φ i|⁻¹(T)`.

Source statement: "Let $T \subseteq |X|$ be closed. An object $E$ of $D(X)$ is supported in $T$ if,
and only if, $E|_{U_i}$ is supported in $|\varphi_i|^{-1}(T)$ for every $i$." -/
theorem lem_sites_local_support (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {T : Set (Pts X)} (hT : IsClosed T)
    (E : D B S hS X) :
    supp X E ⊆ T ↔ ∀ i, supp (U i) ((pull (φ i)).obj E) ⊆ ptsMap (φ i) ⁻¹' T := by
  sorry

end EtaleLocality

section EtaleFunctors

variable {Y' U : AlgebraicSpaces B S hS} {f : Y ⟶ X} {φ : U ⟶ X} {q : Y' ⟶ Y} {p : Y' ⟶ U}

/-- **Lemma 2.4** (`lem:sites-local`), (4), derived direct image: for a cartesian square
`Y' = Y ×_X U` with `φ : U ⟶ X` étale and projections `q` and `p`, there is an isomorphism
`(Rf_*M)|_U ≅ Rp_*(M|_{Y'})`, natural in `M ∈ D(Y)` (Stacks, Tag 08GE).

Source statement: "Let $f\colon Y \to X$ be a morphism of algebraic spaces,
$\varphi\colon U \to X$ an \'{e}tale morphism, and $p\colon Y \times_X U \to U$ the projection. For
$M \in D(Y)$ [...], there are natural isomorphisms: [...]
$(\mathbf{R}f_\ast M)|_U \cong \mathbf{R}p_\ast(M|_{Y \times_X U})$ [...]." -/
theorem lem_sites_local_functors (sq : IsPullback q p f φ)
    (hφ : IsEtale B S hS φ.hom) : Nonempty (push f ⋙ pull φ ≅ pull q ⋙ push p) := by
  sorry

/-- **Lemma 2.4** (`lem:sites-local`), (4), derived pullback: for a commutative square
`φ ∘ p = f ∘ q`, there is an isomorphism `(Lf^*E)|_{Y'} ≅ Lp^*(E|_U)`, natural in `E ∈ D(X)`.  The
printed statement is for the fiber product `Y' = Y ×_X U` with `φ` étale.

Source statement: "[...] $(\mathbf{L}f^\ast E)|_{Y \times_X U} \cong \mathbf{L}p^\ast(E|_U)$
[...]." -/
theorem lem_sites_local_functors_derived_pullback (sq : CommSq q p f φ) :
    Nonempty (pull f ⋙ pull q ≅ pull φ ⋙ pull p) := by
  sorry

/-- **Lemma 2.4** (`lem:sites-local`), (4), derived tensor product: there is an isomorphism
`(E ⊗^L F)|_U ≅ E|_U ⊗^L F|_U`, natural in `E` and `F` in `D(X)` (Stacks, Tag 07A4).  The printed
statement is for an étale morphism `φ : U ⟶ X`.

Source statement: "[...] $(E \otimes^{\mathbf{L}} F)|_U \cong E|_U \otimes^{\mathbf{L}} F|_U$." -/
theorem lem_sites_local_functors_derived_tensor_product (φ : U ⟶ X) :
    Nonempty (Functor.uncurry.obj (tensor X) ⋙ pull φ ≅
      (pull φ).prod (pull φ) ⋙ Functor.uncurry.obj (tensor U)) := by
  sorry

end EtaleFunctors

/-- **Lemma 2.4** (`lem:sites-local`), (5), existence: a quasi-compact algebraic space has a
surjective étale morphism from an affine scheme (Stacks, Tag 03H6).

Source statement: "If $X$ is quasi-compact, then there exists a surjective \'{e}tale morphism
$\operatorname{Spec}(A) \to X$." -/
theorem lem_sites_local_affine_existence (hX : IsQuasiCompactSpace B S hS X.1) :
    ∃ (U : BigFppfOver B S hS) (f : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧ IsEtale B S hS f.hom ∧
        IsSurjective B S hS f.hom := by
  sorry

/-- **Lemma 2.4** (`lem:sites-local`), (5), rings: if `Spec(A)` has an étale morphism to a locally
Noetherian algebraic space, then the ring `A` is Noetherian.  The printed statement is for a
surjective étale morphism to a Noetherian algebraic space.

Source statement: "If $X$ is Noetherian, then the ring $A$ of every such morphism is
Noetherian." -/
theorem lem_sites_local_affine_noetherian_ring
    (hX : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (f : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X) (hf : IsEtale B S hS f.hom) :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) := by
  sorry

/-- **Lemma 2.4** (`lem:sites-local`), (5): a quasi-compact and quasi-separated algebraic space
which is étale over a Noetherian algebraic space is Noetherian (Stacks, Tags 06LT and 04ZK).

Source statement: "In this case, every quasi-compact quasi-separated algebraic space \'{e}tale over
$X$ is Noetherian." -/
theorem lem_sites_local_affine (hX : IsNoetherianSpace X)
    {Y : AlgebraicSpaces B S hS} (hY : IsQuasiCompactSpace B S hS Y.1)
    (hY' : IsQuasiSeparatedSpace Y) (s : Y ⟶ X) (hs : IsEtale B S hS s.hom) :
    IsNoetherianSpace Y := by
  sorry

section FlatPullback

variable {X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (1), exactness: for a flat morphism `g` the
functor `g^*` maps short exact sequences of modules to short exact sequences.  The printed statement
is for quasi-coherent modules.

Source statement: "The functor $g^\ast$ is exact on quasi-coherent modules [...]." -/
theorem lem_preliminaries_flat_pullback_exact_exactness {g : X' ⟶ X} (hg : IsFlatHom g)
    {E : ShortComplex (Space.Modules.{u, u} B S hS X.1 X.2)} (hE : E.ShortExact) :
    (E.map (modulePullback B S hS g)).ShortExact := by
  sorry

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (1), modules: for a flat morphism `g` and a
module `F`, the object `Lg^*F` is the module `g^*F`, naturally in `F`.  The printed statement is for
quasi-coherent modules.

Source statement: "[...] $\mathbf{L}g^\ast\mathcal{F} = g^\ast\mathcal{F}$ for a quasi-coherent
$\mathcal{O}_X$-module $\mathcal{F}$." -/
theorem lem_preliminaries_flat_pullback_exact_modules {g : X' ⟶ X} (hg : IsFlatHom g) (n : ℤ) :
    Nonempty (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n ⋙ pull g ≅
      modulePullback B S hS g ⋙
        DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X'.1 X'.2) n) := by
  sorry

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (1), cohomology sheaves: for a flat morphism
`g`, there is an isomorphism `H^i(Lg^*E) ≅ g^*H^i(E)`, natural in `E`.  The printed statement is for
`E ∈ D_qc(X)`.

Source statement: "For $E \in D_{\operatorname{qc}}(X)$, we have
$\mathcal{H}^i(\mathbf{L}g^\ast E) \cong g^\ast\mathcal{H}^i(E)$ for all $i$." -/
theorem lem_preliminaries_flat_pullback_exact_cohomology_sheaves {g : X' ⟶ X} (hg : IsFlatHom g)
    (i : ℤ) :
    Nonempty (pull g ⋙ DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X'.1 X'.2) i ≅
      DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i ⋙
        modulePullback B S hS g) := by
  sorry

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (1), bounds: for a flat morphism `g`, the
functor `Lg^*` maps `D^{≤n}_qc(X)` into `D^{≤n}_qc(X')` and `D^{≥n}_qc(X)` into `D^{≥n}_qc(X')`.

Source statement: "In particular, $\mathbf{L}g^\ast$ maps $D^{\leq n}_{\operatorname{qc}}(X)$ into
$D^{\leq n}_{\operatorname{qc}}(X^\prime)$ and $D^{\geq n}_{\operatorname{qc}}(X)$ into
$D^{\geq n}_{\operatorname{qc}}(X^\prime)$ for every $n$." -/
theorem lem_preliminaries_flat_pullback_exact {g : X' ⟶ X} (hg : IsFlatHom g) {E : D B S hS X}
    (hE : Dqc X E) (n : ℤ) :
    Dqc X' ((pull g).obj E) ∧ (E.IsLE n → ((pull g).obj E).IsLE n) ∧
      (E.IsGE n → ((pull g).obj E).IsGE n) := by
  sorry

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (2), modules: for a morphism `g : X' ⟶ X`
with `X'` locally Noetherian, the functor `g^*` maps coherent modules to coherent modules (Stacks,
Tag 07UB).  The printed statement is for a flat morphism of locally Noetherian algebraic spaces.

Source statement: "If $X$ and $X^\prime$ are locally Noetherian, then $g^\ast$ maps coherent modules
to coherent modules." -/
theorem lem_preliminaries_flat_pullback_coh_modules (g : X' ⟶ X)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {F : Space.Modules.{u, u} B S hS X.1 X.2} (hF : IsCoherent B S hS X.1 X.2 F) :
    IsCoherent B S hS X'.1 X'.2 ((modulePullback B S hS g).obj F) := by
  sorry

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (2), complexes bounded above: for a flat
morphism `g : X' ⟶ X` with `X'` locally Noetherian, the functor `Lg^*` maps `D^-_coh(X)` into
`D^-_coh(X')`.

Source statement: "In particular, $\mathbf{L}g^\ast$ maps $D^-_{\operatorname{coh}}(X)$ into
$D^-_{\operatorname{coh}}(X^\prime)$ [...]." -/
theorem lem_preliminaries_flat_pullback_coh_bounded_above {g : X' ⟶ X} (hg : IsFlatHom g)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :
    DminusCoh X ≤ (DminusCoh X').inverseImage (pull g) := by
  sorry

/-- **Lemma 2.10** (`lem:preliminaries-flat-pullback`), (2), bounded complexes with supports: for a
flat morphism `g : X' ⟶ X` with `X'` locally Noetherian and a subset `T` of `|X|`, the functor
`Lg^*` maps a bounded complex with coherent cohomology sheaves which is supported in `T` to a
bounded complex with coherent cohomology sheaves which is supported in `|g|⁻¹(T)`.

Source statement: "[...] $\mathbf{L}g^\ast$ maps [...] $D^b_{\operatorname{coh},T}(X)$ into
$D^b_{\operatorname{coh},|g|^{-1}(T)}(X^\prime)$ for every closed subset $T \subseteq |X|$." -/
theorem lem_preliminaries_flat_pullback_coh {g : X' ⟶ X} (hg : IsFlatHom g)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {T : Set (Pts X)} {E : D B S hS X} (hE : DerivedCategoryB.derivedCategoryBBounded (coh X) E)
    (hT : supp X E ⊆ T) :
    (DerivedCategoryB.derivedCategoryBBounded (coh X')).inverseImage (pull g) E ∧
      supp X' ((pull g).obj E) ⊆ ptsMap g ⁻¹' T := by
  sorry

end FlatPullback

section RegularCompletion

open IsLocalRing

/-- **Lemma 2.19** (`lem:regular-completion`): let `(R, 𝔪, k) → (R', 𝔪', k')` be a flat local
homomorphism of Noetherian local rings such that `𝔪R' = 𝔪'` and `k'/k` is separable algebraic, and
`f : Y ⟶ Spec R` a proper morphism from a regular algebraic space.  Then `Y' = Y ×_R Spec R'` is
regular and Noetherian.  Here `T` and `T'` are the schemes `Spec R` and `Spec R'` over the base `S`.

Source statement: "Let $(R,\mathfrak{m},k) \to (R^\prime,\mathfrak{m}^\prime,k^\prime)$ be a flat
local homomorphism of Noetherian local rings. Suppose that $\mathfrak{m}R^\prime =
\mathfrak{m}^\prime$ and that $k^\prime$ is a separable algebraic extension of $k$ [...]. Consider a
proper morphism $Y \to \operatorname{Spec}(R)$ from a regular Noetherian algebraic space $Y$. Then
$Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(R^\prime)$ is regular and Noetherian."

The space `Y` is Noetherian because it is proper over `Spec R`. -/
theorem lem_regular_completion
    {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] [Module.Flat R R']
    [Algebra.IsSeparable (ResidueField R) (ResidueField R')] [IsNoetherianRing R]
    [IsNoetherianRing R'] (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    {T T' : BigFppfOver B S hS} (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    (e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of R')) (i : T' ⟶ T)
    (hi : (BigFppfOver.toScheme B S hS).map i ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    {Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ yonedaSpace B S hS T} {g : Y' ⟶ Y}
    {f' : Y' ⟶ yonedaSpace B S hS T'} (sq : IsPullback g f' f (representedSpaceMap B S hS i))
    (hf : IsProperHom f) (hY : IsRegularSpace Y) :
    IsRegularSpace Y' ∧ IsNoetherianSpace Y' := by
  sorry

/-- **Lemma 2.19** (`lem:regular-completion`), (the example): the residue field of the completion
`R^` of a Noetherian local ring `R` is separable over that of `R`, as the two are equal.  The
other hypotheses on `R → R^` hold by Reminder 5.3.

Source statement: "(e.g. $R^\prime = \widehat{R}$ [Tags 00MB and 031C])" -/
theorem lem_regular_completion_example (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    Algebra.IsSeparable (ResidueField R) (ResidueField (AdicCompletion (maximalIdeal R) R)) := by
  sorry

end RegularCompletion

/-- **Lemma 2.21** (`lem:spaces-qe`), (1): a scheme is quasi-excellent as an algebraic space if and
only if it is a quasi-excellent scheme (Stacks, Tag 0HA7).  The printed statement is for a
Noetherian scheme.

Source statement: "Suppose that $X$ is a scheme. Then $X$ is quasi-excellent in the sense of
[Definition 2.20] if, and only if, it is a quasi-excellent scheme [...]." -/
theorem lem_spaces_qe_scheme (T : BigFppfOver B S hS) :
    IsQuasiExcellentSpace (AlgebraicGeometry.yonedaSpace B S hS T) ↔
      IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj T) := by
  sorry

/-- **Lemma 2.21** (`lem:spaces-qe`), (2): a scheme `U` with an étale morphism to a quasi-excellent
algebraic space is quasi-excellent, and its local rings are quasi-excellent Noetherian local rings.
The printed statement is for Noetherian `X` and `U`.

Source statement: "Suppose that $X$ is quasi-excellent. Then every Noetherian scheme $U$ with an
\'{e}tale morphism $U \to X$ is a quasi-excellent scheme. Moreover, every local ring of such a $U$
is a quasi-excellent Noetherian local ring." -/
theorem lem_spaces_qe_etale {X : AlgebraicSpaces B S hS}
    (h : IsQuasiExcellentSpace X) {U : BigFppfOver B S hS}
    (a : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X)
    (ha : IsEtale B S hS a.hom) :
    IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj U) ∧
      ∀ u : (BigFppfOver.toScheme B S hS).obj U,
        IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
          IsQuasiExcellent (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) := by
  sorry

section ZariskiSite

open AlgebraicGeometry.BigFppfOver DCAG.DerivedTensor.RingedSite DerivedCategory.TStructure
open Opposite

variable (T : BigFppfOver B S hS)

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), the equivalence: the functor `Lε_X^*` restricts to
an equivalence `D_qc(X_Zar) ⥤ D_qc(X)`, and `R(ε_X)_*` is a quasi-inverse: it maps `D_qc(X)` into
`D_qc(X_Zar)`, and the unit and the counit of `Lε_X^* ⊣ R(ε_X)_*` are isomorphisms on `D_qc`.
This is AxiomMath's `representedZariskiQuasicoherentDerivedEquivalence` ([Stacks, Tag 071Q]).

Source statement: "The functor $\mathbf{L}\varepsilon_X^\ast$ restricts to an equivalence
$D_{\operatorname{qc}}(X_{\textrm{Zar}}) \to D_{\operatorname{qc}}(X)$ with quasi-inverse
$\mathbf{R}(\varepsilon_X)_\ast$. [...]" -/
theorem lem_sites_comparison_equivalence :
    IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T))
        (Dqc (schemeSpace T)) (schemeAssociated T) ∧
      (∀ E, Dqc (schemeSpace T) E → DCAG.Duality.derivedQuasiCoherent
        ((toScheme B S hS).obj T) ((schemeRestriction T).obj E)) ∧
      (∀ E, DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) E →
        IsIso ((schemeAssociatedAdjunction T).unit.app E)) ∧
      ∀ E, Dqc (schemeSpace T) E → IsIso ((schemeAssociatedAdjunction T).counit.app E) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), cohomology sheaves: there are isomorphisms
`H^i(Lε_X^*E) ≅ ε_X^*H^i(E)`, natural in `E ∈ D(X_Zar)`.

Source statement: "For $E, F \in D(X_{\textrm{Zar}})$, there exist natural isomorphisms
$$\mathcal{H}^i(\mathbf{L}\varepsilon_X^\ast E) \cong \varepsilon_X^\ast\mathcal{H}^i(E),$$
[...]" -/
theorem lem_sites_comparison_equivalence_cohomology_sheaves (i : ℤ) :
    Nonempty (schemeAssociated T ⋙ DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T))) i ≅
      DerivedCategory.homologyFunctor ((toScheme B S hS).obj T).Modules i ⋙
        schemeAssociatedModule T) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), derived tensor products: there are isomorphisms
`Lε_X^*(E ⊗^L F) ≅ Lε_X^*E ⊗^L Lε_X^*F`, natural in `E, F ∈ D(X_Zar)` ([Stacks, Tag 07A4]).

Source statement: "For $E, F \in D(X_{\textrm{Zar}})$, there exist natural isomorphisms [...]
$$\mathbf{L}\varepsilon_X^\ast(E \otimes^{\mathbf{L}} F) \cong
\mathbf{L}\varepsilon_X^\ast E \otimes^{\mathbf{L}} \mathbf{L}\varepsilon_X^\ast F.$$" -/
theorem lem_sites_comparison_equivalence_derived_tensor_products :
    Nonempty (Functor.uncurry.obj (derivedTensorProductFunctor
          ((toScheme B S hS).obj T).toRingedSpace.sheaf) ⋙ schemeAssociated T ≅
      (schemeAssociated T).prod (schemeAssociated T) ⋙
        Functor.uncurry.obj (tensor (schemeSpace T))) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), truncations: the functor `Lε_X^*` commutes with
the truncations `τ^{≤ n}` and `τ^{≥ n}`, naturally.

Source statement: "In particular, $\mathbf{L}\varepsilon_X^\ast$ commutes with the
truncations." -/
theorem lem_sites_comparison_equivalence_truncations (n : ℤ) :
    Nonempty (t.truncLE n ⋙ schemeAssociated T ≅ schemeAssociated T ⋙ t.truncLE n) ∧
      Nonempty (t.truncGE n ⋙ schemeAssociated T ≅ schemeAssociated T ⋙ t.truncGE n) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (1), cohomology groups: for `E ∈ D_qc(X_Zar)` the
functor `Lε_X^*` and the isomorphism `Lε_X^*𝒪_{X_Zar} ≅ 𝒪_X` induce an isomorphism
of `Γ(X, 𝒪_X)`-modules from `H^i(X_Zar, E) = Hom(𝒪_{X_Zar}, E[i])` to
`H^i(X, Lε_X^*E) = Hom(𝒪_X, (Lε_X^*E)[i])`.  A function acts by multiplication, by the linear
structures of `X` as a scheme over `Spec Γ(X, 𝒪_X)`.

Source statement: "Moreover, for $E \in D_{\operatorname{qc}}(X_{\textrm{Zar}})$, we have
$$H^i(X_{\textrm{Zar}}, E) \cong H^i(X, \mathbf{L}\varepsilon_X^\ast E).$$" -/
theorem lem_sites_comparison_equivalence_cohomology_groups
    (E : DerivedCategory ((toScheme B S hS).obj T).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) E) (i : ℤ) :
    letI : Linear Γ((toScheme B S hS).obj T, ⊤)
        (Scheme.Modules.Sheaves ((toScheme B S hS).obj T)) :=
      modulesLinear _ (Over.mk ((toScheme B S hS).map (𝟙 T) ≫ ((toScheme B S hS).obj T).toSpecΓ))
    letI := modulesLinearOver Γ((toScheme B S hS).obj T, ⊤) ((toScheme B S hS).obj T).toSpecΓ
      (schemeSpaceMap (𝟙 T))
    Nonempty ((Scheme.Modules.structureSheaf ((toScheme B S hS).obj T) ⟶ E⟦i⟧)
      ≃ₗ[Γ((toScheme B S hS).obj T, ⊤)]
        (structureObj (schemeSpace T) ⟶ ((schemeAssociated T).obj E)⟦i⟧)) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (2), the equivalence: the functor `ε_X^*` restricts to
an equivalence from the quasi-coherent modules on `X_Zar` to those on `X`, and `(ε_X)_*` is a
quasi-inverse: it preserves quasi-coherence, and the unit and the counit of `ε_X^* ⊣ (ε_X)_*` are
isomorphisms on quasi-coherent modules.

Source statement: "The functor $\varepsilon_X^\ast$ is an equivalence from the quasi-coherent
modules on $X_{\textrm{Zar}}$ to the quasi-coherent modules on $X$. Its quasi-inverse is
$(\varepsilon_X)_\ast$. [...]" -/
theorem lem_sites_comparison_modules :
    IsEquivalenceOn (SheafOfModules.isQuasicoherent ((toScheme B S hS).obj T).ringCatSheaf)
        (qcoh (schemeSpace T)) (schemeAssociatedModule T) ∧
      (∀ M, qcoh (schemeSpace T) M → ((schemeRestrictionModule T).obj M).IsQuasicoherent) ∧
      (∀ F : ((toScheme B S hS).obj T).Modules, F.IsQuasicoherent →
        IsIso ((schemeAssociatedModuleAdjunction T).unit.app F)) ∧
      ∀ M, qcoh (schemeSpace T) M → IsIso ((schemeAssociatedModuleAdjunction T).counit.app M) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (2), sections: for a quasi-coherent module `F` on
`X_Zar`, the value of `ε_X^*F` on an étale morphism `φ : U ⟶ X` is `Γ(U, φ_Zar^*F)`, compatibly with
the restriction along the morphisms `U' ⟶ U` over `X` and with the multiplication by functions on
`U`.

Source statement: "For a quasi-coherent module $\mathcal{F}$ on $X_{\textrm{Zar}}$, the value of
$\varepsilon_X^\ast\mathcal{F}$ on an étale morphism $\varphi\colon U \to X$ from a scheme is
$\Gamma(U, \varphi_{\textrm{Zar}}^\ast\mathcal{F})$." -/
theorem lem_sites_comparison_modules_sections (F : ((toScheme B S hS).obj T).Modules)
    [F.IsQuasicoherent] :
    ∃ e : ∀ (V : BigFppfOver B S hS) (φ : V ⟶ T) (hφ : Etale ((toScheme B S hS).map φ)),
      ((schemeAssociatedModule T).obj F).val.presheaf.obj (op (etaleSiteObject φ hφ)) ≅
        Γ((Scheme.Modules.pullback ((toScheme B S hS).map φ)).obj F, ⊤),
      (∀ (V V' : BigFppfOver B S hS) (φ : V ⟶ T) (φ' : V' ⟶ T)
        (hφ : Etale ((toScheme B S hS).map φ)) (hφ' : Etale ((toScheme B S hS).map φ'))
        (g : V' ⟶ V) (hg : g ≫ φ = φ'),
        ((schemeAssociatedModule T).obj F).val.presheaf.map (etaleSiteHom hφ hφ' g hg).op ≫
            (e V' φ' hφ').hom =
          (e V φ hφ).hom ≫ pullbackSectionsRestriction F g hg) ∧
      ∀ (V : BigFppfOver B S hS) (φ : V ⟶ T) (hφ : Etale ((toScheme B S hS).map φ))
        (r : Γ((toScheme B S hS).obj V, ⊤))
        (x : ((schemeAssociatedModule T).obj F).val.obj (op (etaleSiteObject φ hφ))),
        (e V φ hφ).hom (etaleSiteObjectFunctions φ hφ r • x) = r • (e V φ hφ).hom x := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (2), complexes: for `X` locally Noetherian, `Lε_X^*`
restricts to equivalences `D^-_coh(X_Zar) ⥤ D^-_coh(X)` and `D^b_coh(X_Zar) ⥤ D^b_coh(X)`, for the
complexes with coherent cohomology sheaves that are bounded above, respectively bounded.

Source statement: "If $X$ is locally Noetherian, then $\mathbf{L}\varepsilon_X^\ast$ restricts to
equivalences between the categories $D^-_{\operatorname{coh}}$ and between the categories
$D^b_{\operatorname{coh}}$, [...]" -/
theorem lem_sites_comparison_modules_complexes [IsLocallyNoetherian ((toScheme B S hS).obj T)] :
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBMinus
        fun F : ((toScheme B S hS).obj T).Modules ↦ F.IsCoherent)
      (DminusCoh (schemeSpace T)) (schemeAssociated T) ∧
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBBounded
        fun F : ((toScheme B S hS).obj T).Modules ↦ F.IsCoherent)
      (DerivedCategoryB.derivedCategoryBBounded (coh (schemeSpace T))) (schemeAssociated T) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (2), coherence: for `X` locally Noetherian, a
quasi-coherent module `F` on `X_Zar` is coherent if and only if `ε_X^*F` is coherent. This is
AxiomMath's `isCoherent_representedQuasicoherentSchemeEquivalence_iff` ([Stacks, Tag 05VG]).

Source statement: "If $X$ is locally Noetherian, then [...] $\mathcal{F}$ is coherent if, and only
if, $\varepsilon_X^\ast\mathcal{F}$ is coherent." -/
theorem lem_sites_comparison_modules_coherence [IsLocallyNoetherian ((toScheme B S hS).obj T)]
    (F : ((toScheme B S hS).obj T).Modules)
    (hF : F.IsQuasicoherent) :
    F.IsCoherent ↔ coh (schemeSpace T) ((schemeAssociatedModule T).obj F) := by
  sorry

variable {Y X : BigFppfOver B S hS} (f : Y ⟶ X)

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), derived pullbacks: for a morphism of schemes
`f : Y ⟶ X`, there is an isomorphism `θ : Lf^* ∘ Lε_X^* ≅ Lε_Y^* ∘ Lf_Zar^*` of functors on
`D(X_Zar)`.

Source statement: "Let $f\colon Y \to X$ be a morphism of schemes. On $D(X_{\textrm{Zar}})$, there
exists an isomorphism of functors
$$\theta\colon \mathbf{L}f^\ast \circ \mathbf{L}\varepsilon_X^\ast \to
\mathbf{L}\varepsilon_Y^\ast \circ \mathbf{L}f_{\textrm{Zar}}^\ast.$$" -/
theorem lem_sites_comparison_morphisms_derived_pullbacks :
    Nonempty (schemeAssociated X ⋙ pull (schemeSpaceMap f) ≅
      Scheme.Modules.derivedPullback ((toScheme B S hS).map f) ⋙ schemeAssociated Y) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), supports: let `Z ⊆ |X|` be closed, with open
complement `U`. An object `E` of `D_qc(X_Zar)` vanishes on `U` if and only if `Lε_X^*E` is
supported in `Z`. The points of the scheme and of the algebraic space are identified by AxiomMath's
`schemePointsHomeomorph`.

Source statement: "In particular, for a closed subset $T \subseteq |X|$, an object $E$ of
$D_{\operatorname{qc}}(X_{\textrm{Zar}})$ vanishes on $X \setminus T$ if, and only if,
$\mathbf{L}\varepsilon_X^\ast E$ is supported in $T$." -/
theorem lem_sites_comparison_morphisms_supports (U : ((toScheme B S hS).obj X).Opens)
    (E : DerivedCategory ((toScheme B S hS).obj X).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj X) E) :
    IsZero ((Scheme.Modules.derivedPullback U.ι).obj E) ↔
      supp (schemeSpace X) ((schemeAssociated X).obj E) ⊆
        schemePointsHomeomorph B S hS X ⁻¹' (U : Set ((toScheme B S hS).obj X))ᶜ := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), derived direct images: for `f : Y ⟶ X`
quasi-compact and quasi-separated, the mate `ρ : Lε_X^* ∘ Rf_{Zar,*} ⟶ Rf_* ∘ Lε_Y^*` of `θ` is an
isomorphism on `D_qc(Y_Zar)`, and `ρ_{Lf_Zar^*E} ∘ Lε_X^*(η^Zar_E) = Rf_*(θ_E) ∘ η_{Lε_X^*E}` for
the units `η^Zar` and `η` of the two adjunctions. The identity holds for every `E` in `D(X_Zar)`.

Source statement: "If $f$ is quasi-compact quasi-separated, then there exists an isomorphism of
functors $$\rho\colon \mathbf{L}\varepsilon_X^\ast \circ \mathbf{R}f_{\textrm{Zar},\ast} \to
\mathbf{R}f_\ast \circ \mathbf{L}\varepsilon_Y^\ast$$ on $D_{\operatorname{qc}}(Y_{\textrm{Zar}})$
with the following property. For every $E \in D_{\operatorname{qc}}(X_{\textrm{Zar}})$, the units
[...] satisfy $$\rho_{\mathbf{L}f_{\textrm{Zar}}^\ast E} \circ
\mathbf{L}\varepsilon_X^\ast(\eta^{\textrm{Zar}}_E) = \mathbf{R}f_\ast(\theta_E) \circ
\eta_{\mathbf{L}\varepsilon_X^\ast E}.$$" -/
theorem lem_sites_comparison_morphisms [QuasiCompact ((toScheme B S hS).map f)]
    [QuasiSeparated ((toScheme B S hS).map f)] :
    (∀ E, DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj Y) E →
      IsIso ((schemeAssociatedPushMap f).app E)) ∧
    ∀ E, (schemeAssociated X).map ((Scheme.Modules.derivedPullbackPushforwardAdjunction
          ((toScheme B S hS).map f)).unit.app E) ≫ (schemeAssociatedPushMap f).app
            ((Scheme.Modules.derivedPullback ((toScheme B S hS).map f)).obj E) =
      (pullPushAdj (schemeSpaceMap f)).unit.app ((schemeAssociated X).obj E) ≫
        (push (schemeSpaceMap f)).map ((schemeAssociatedPullIso f).hom.app E) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), units: for `f : Y ⟶ X` quasi-compact and
quasi-separated and `E ∈ D_qc(X_Zar)`, the unit `E ⟶ Rf_{Zar,*}Lf_Zar^*E` is an isomorphism if and
only if the unit `Lε_X^*E ⟶ Rf_*Lf^*Lε_X^*E` is.

Source statement: "In particular, $\eta^{\textrm{Zar}}_E$ is an isomorphism if, and only if,
$\eta_{\mathbf{L}\varepsilon_X^\ast E}$ is." -/
theorem lem_sites_comparison_morphisms_units
    [QuasiCompact ((toScheme B S hS).map f)] [QuasiSeparated ((toScheme B S hS).map f)]
    (E : DerivedCategory ((toScheme B S hS).obj X).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj X) E) :
    IsIso ((Scheme.Modules.derivedPullbackPushforwardAdjunction
        ((toScheme B S hS).map f)).unit.app E) ↔
      IsIso ((pullPushAdj (schemeSpaceMap f)).unit.app ((schemeAssociated X).obj E)) := by
  sorry

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), structure sheaves: for `f : Y ⟶ X` quasi-compact
and quasi-separated, `𝒪_X ⟶ Rf_*𝒪_Y` is an isomorphism on the Zariski sites if and only if it is
one on the small étale sites.

Source statement: "Consequently, $\mathcal{O}_{X_{\textrm{Zar}}} \to
\mathbf{R}f_{\textrm{Zar},\ast}\mathcal{O}_{Y_{\textrm{Zar}}}$ is an isomorphism if, and only if,
$\mathcal{O}_X \to \mathbf{R}f_\ast\mathcal{O}_Y$ is." -/
theorem lem_sites_comparison_morphisms_structure_sheaves
    [QuasiCompact ((toScheme B S hS).map f)] [QuasiSeparated ((toScheme B S hS).map f)] :
    IsIso (schemeStructureUnit ((toScheme B S hS).map f)) ↔
      IsIso (structureUnit (schemeSpaceMap f)) := by
  sorry

end ZariskiSite

section AffineScheme

open AlgebraicGeometry.BigFppfOver DCAG.AlgebraicSpace.Affine

variable (U : BigFppfOver B S hS) [IsAffine ((toScheme B S hS).obj U)]

/-- **Lemma 2.6** (`lem:sites-affine`), (1), the equivalence: the functor `Φ : M ↦ Lε_X^*(M^~)`
induces an equivalence `D(A) ⥤ D_qc(X)` with quasi-inverse `RΓ(X, -)`: the unit of
`Φ ⊣ RΓ(X, -)` is an isomorphism, and the counit is one on `D_qc(X)`. This is AxiomMath's
`representedAffineDerivedEquivalence` ([Stacks, Tag 06Z0]). The ring `A` is the ring of global
functions of the affine scheme `X`.

Source statement: "The functor $M \mapsto \mathbf{L}\varepsilon_X^\ast\widetilde{M}$ induces an
equivalence $D(A) \to D_{\operatorname{qc}}(X)$ with quasi-inverse
$\mathbf{R}\Gamma(X, -)$. [...]" -/
theorem lem_sites_affine_equivalence :
    IsEquivalenceOn ⊤ (Dqc (space U)) (derivedAssociated U) ∧
      (∀ M, IsIso ((derivedAssociatedAdjunction U).unit.app M)) ∧
      ∀ E, Dqc (space U) E → IsIso ((derivedAssociatedAdjunction U).counit.app E) := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (1), the functor: the functor `Φ` is the composite of
`M ↦ M^~`, from `D(A)` to the derived category of modules on `(Spec A)_Zar`, of the derived pullback
along the isomorphism `X ≅ Spec A`, and of `Lε_X^*`.

Source statement: "The functor $M \mapsto \mathbf{L}\varepsilon_X^\ast\widetilde{M}$ [...]" -/
theorem lem_sites_affine_equivalence_functor :
    Nonempty (derivedAssociated U ≅
      (tilde.functor Γ((toScheme B S hS).obj U, ⊤)).mapDerivedCategory ⋙
        Scheme.Modules.derivedPullback ((toScheme B S hS).obj U).isoSpec.hom ⋙
          schemeAssociated U) := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (1), derived tensor products: there are isomorphisms
`Φ(M ⊗^L_A N) ≅ Φ(M) ⊗^L Φ(N)`, natural in `M, N ∈ D(A)`. This is AxiomMath's
`representedAffineDerivedTensorBifunctorIso` ([Stacks, Tag 08DX]).

Source statement: "Moreover, it is compatible with derived tensor products." -/
theorem lem_sites_affine_equivalence_derived_tensor_products :
    Nonempty ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
          Γ((toScheme B S hS).obj U, ⊤)).tensor ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedAssociated U) ≅
      derivedAssociated U ⋙ tensor (space U) ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedAssociated U)) := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (1), cohomology: let `E ∈ D_qc(X)` correspond to `M ∈ D(A)`.
Then `H^i(M) ≅ H^i(RΓ(X, E)) ≅ Γ(X, ℋ^i(E))` as `A`-modules, `H^i(X, E) = Hom(𝒪_X, E[i])` is
isomorphic to `H^i(M)`, and `ℋ^i(E) ≅ ε_X^*(H^i(M)^~)`.

Source statement: "If $E \in D_{\operatorname{qc}}(X)$ corresponds to $M \in D(A)$, then
$$H^i(M) \cong H^i(X, E) \cong \Gamma(X, \mathcal{H}^i(E))
\textrm{ and } \mathcal{H}^i(E) \cong \varepsilon_X^\ast\widetilde{H^i(M)}.$$" -/
theorem lem_sites_affine_equivalence_cohomology
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ i).obj M ≅
        (DerivedCategory.homologyFunctor _ i).obj ((derivedSections U).obj E)) ∧
      Nonempty ((structureObj (space U) ⟶ E⟦i⟧) ≃+
        (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj
          M) ∧
      Nonempty ((DerivedCategory.homologyFunctor _ i).obj ((derivedSections U).obj E) ≅
        (sections U).obj ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj E)) ∧
      Nonempty ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj E ≅
        (associated U).obj ((DerivedCategory.homologyFunctor _ i).obj M)) := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (1), vanishing: `H^i(X, F) = 0` for `i > 0` and every
quasi-coherent module `F` on `X`.

Source statement: "In particular, $H^i(X, \mathcal{F}) = 0$ for $i > 0$ and every quasi-coherent
$\mathcal{O}_X$-module $\mathcal{F}$." -/
theorem lem_sites_affine_equivalence_vanishing (F : Space.Modules.{u, u} B S hS (space U).1
    (space U).2)
    (hF : F.IsQuasicoherentOnSite) {i : ℤ} (hi : 0 < i) :
    Subsingleton (structureObj (space U) ⟶
      ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS (space U).1 (space U).2) 0).obj F)⟦i⟧) := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (2): for `A` Noetherian, the equivalence `D(A) ≌ D_qc(X)`
restricts to equivalences from `D^b_coh(A)`, the bounded complexes with finitely generated
cohomology modules, to `D^b_coh(X)`, and from the pseudocoherent complexes to `D^-_coh(X)`.

Source statement: "If $A$ is Noetherian, then under this equivalence
$D^b_{\operatorname{coh}}(X)$ corresponds to $D^b_{\operatorname{coh}}(A)$, and
$D^-_{\operatorname{coh}}(X)$ to the pseudocoherent complexes." -/
theorem lem_sites_affine_coherent
    [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)] :
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBBounded
        fun N : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) ↦
          Module.Finite Γ((toScheme B S hS).obj U, ⊤) N)
      (DerivedCategoryB.derivedCategoryBBounded (coh (space U))) (derivedAssociated U) ∧
    IsEquivalenceOn (fun M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ↦
        DCAG.PseudoCoherence.IsPseudoCoherent M)
      (DminusCoh (space U)) (derivedAssociated U) := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (3): let `I ⊆ A` be a finitely generated ideal, and let
`E ∈ D_qc(X)` correspond to `M ∈ D(A)`. Then `supp(E) ⊆ V(I)` if and only if every element of every
`H^i(M)` is annihilated by a power of `I`.

Source statement: "Let $I \subseteq A$ be a finitely generated ideal. Suppose that
$E \in D_{\operatorname{qc}}(X)$ corresponds to $M$. Then $E$ is supported in $V(I)$ if, and only
if, every element of every $H^i(M)$ is annihilated by a power of $I$. [...]" -/
theorem lem_sites_affine_support (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) (hI : I.FG)
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E) :
    supp (space U) E ⊆ zeroLocusPoints U I ↔
      ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M),
        ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0 := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (3), finite length: let `A` be a Noetherian local ring with
maximal ideal `𝔪`, and let `E ∈ D^b_coh(X)` correspond to `M ∈ D(A)`. Then `supp(E) ⊆ V(𝔪)` if and
only if the modules `H^i(M)` have finite length.

Source statement: "If $A$ is a Noetherian local ring with maximal ideal $I$ and
$E \in D^b_{\operatorname{coh}}(X)$, then this holds if, and only if, the modules $H^i(M)$ have
finite length." -/
theorem lem_sites_affine_support_finite_length
    [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)] [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E)
    (hE : DerivedCategoryB.derivedCategoryBBounded (coh (space U)) E) :
    supp (space U) E ⊆
        zeroLocusPoints U (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) ↔
      ∀ i : ℤ, IsFiniteLength Γ((toScheme B S hS).obj U, ⊤) ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M) := by
  sorry

variable {U' U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- **Lemma 2.6** (`lem:sites-affine`), (4), the functors: for a morphism `g : X' ⟶ X` of affine
schemes with rings of global functions `A'` and `A`, there are isomorphisms
`Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')` and `Φ ∘ res ≅ Rg_* ∘ Φ'`.

Source statement: "Let $A \to A^\prime$ be a ring homomorphism. Denote by
$g\colon \operatorname{Spec}(A^\prime) \to \operatorname{Spec}(A)$ the corresponding morphism. Under
the equivalences of [(1)], $\mathbf{L}g^\ast$ corresponds to $- \otimes^{\mathbf{L}}_A A^\prime$ and
$\mathbf{R}g_\ast$ to the restriction of scalars $D(A^\prime) \to D(A)$. [...]" -/
theorem lem_sites_affine_morphism_functors :
    Nonempty (derivedAssociated U ⋙ pull (schemeSpaceMap g) ≅
        derivedExtendScalars g ⋙ derivedAssociated U') ∧
      Nonempty (derivedRestrictScalars g ⋙ derivedAssociated U ≅
        derivedAssociated U' ⋙ push (schemeSpaceMap g)) := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (4): let `θ : Lg^* ∘ Φ ≅ Φ' ∘ (- ⊗^L_A A')` be the
isomorphism of `derivedAssociatedPullIso`. Its mate `ρ : Φ ∘ res ⟶ Rg_* ∘ Φ'` is an isomorphism, and
these two isomorphisms identify the units and the counits:
`ρ_{M ⊗^L A'} ∘ Φ(η_M) = Rg_*(θ_M) ∘ η_{Φ(M)}` for `M ∈ D(A)`, and
`Φ'(ε_N) ∘ θ_{res N} = ε_{Φ'(N)} ∘ Lg^*(ρ_N)` for `N ∈ D(A')`. Every object of `D_qc(X)` and of
`D_qc(X')` is isomorphic to some `Φ(M)` and some `Φ'(N)`, by (1).

Source statement: "[...] Moreover, these correspondences identify the unit and the counit of the
adjunction between $\mathbf{L}g^\ast$ and $\mathbf{R}g_\ast$ on $D_{\operatorname{qc}}$ with those
of the adjunction between $- \otimes^{\mathbf{L}}_A A^\prime$ and the restriction of scalars." -/
theorem lem_sites_affine_morphism :
    IsIso (derivedAssociatedPushMap g) ∧
      (∀ M, (derivedAssociated U).map ((derivedExtendRestrictScalarsAdj g).unit.app M) ≫
          (derivedAssociatedPushMap g).app ((derivedExtendScalars g).obj M) =
        (pullPushAdj (schemeSpaceMap g)).unit.app ((derivedAssociated U).obj M) ≫
          (push (schemeSpaceMap g)).map ((derivedAssociatedPullIso g).hom.app M)) ∧
      ∀ N, (derivedAssociatedPullIso g).hom.app ((derivedRestrictScalars g).obj N) ≫
          (derivedAssociated U').map ((derivedExtendRestrictScalarsAdj g).counit.app N) =
        (pull (schemeSpaceMap g)).map ((derivedAssociatedPushMap g).app N) ≫
          (pullPushAdj (schemeSpaceMap g)).counit.app ((derivedAssociated U').obj N) := by
  sorry

/-- **Lemma 2.6** (`lem:sites-affine`), (5): let `f : Y ⟶ X` be a quasi-compact and quasi-separated
morphism from an algebraic space `Y` to the affine scheme `X`, and let `E ∈ D_qc(Y)`. Then `Rf_*E`
corresponds to `RΓ(Y, E)`, that is, `Φ(RΓ(Y, E)) ≅ Rf_*E`; and `H^i(Y, E) = Hom(𝒪_Y, E[i])` is
isomorphic to `Γ(X, R^i f_*E)`, as is the `A`-module `H^i(RΓ(Y, E))`.

Source statement: "Let $f\colon Y \to X$ be a quasi-compact quasi-separated morphism from an
algebraic space $Y$. Pick $E \in D_{\operatorname{qc}}(Y)$. Then $\mathbf{R}f_\ast E$ corresponds to
$\mathbf{R}\Gamma(Y, E)$, and $H^i(Y, E) \cong \Gamma(X, \mathbf{R}^if_\ast E)$." -/
theorem lem_sites_affine_global
    (U : BigFppfOver B S hS)
    [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS} (f : Y ⟶ space U)
    (hqc : IsQuasiCompact B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    (E : D B S hS Y) (hE : Dqc Y E) :
    Nonempty ((derivedAssociated U).obj ((derivedGlobalSections U f).obj E) ≅ (push f).obj E) ∧
      ∀ i : ℤ,
        Nonempty ((structureObj Y ⟶ E⟦i⟧) ≃+ (sections U).obj ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj ((push f).obj E))) ∧
        Nonempty ((DerivedCategory.homologyFunctor _ i).obj ((derivedGlobalSections U f).obj E) ≅
          (sections U).obj ((DerivedCategory.homologyFunctor
            (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj ((push f).obj E))) := by
  sorry

end AffineScheme

section ZariskiQuotient

open AlgebraicGeometry.BigFppfOver

variable {Y X : BigFppfOver B S hS} (f : Y ⟶ X)
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj Y)]
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj X)]
  [AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
  (T : TopologicalSpace.Closeds ((toScheme B S hS).obj X))

/-- **Lemma 2.14** (`lem:spaces-unit-sites`), the functor: for a proper morphism `f : Y ⟶ X` of
Noetherian schemes and a closed subset `T`, the functor `schemeQuotientPush f T` from the Verdier
quotient of `𝒜_Zar` by the kernel of `Rf_{Zar,*}` to `ℬ_Zar` is exact, and its composite with the
quotient functor is `Rf_{Zar,*}`.

Source statement: "Let $p\colon S^\prime \to S$ be a proper morphism of Noetherian schemes and
$T \subseteq |S|$ a closed subset. Denote by $\mathcal{A}_{\textrm{Zar}}$ the full subcategory of
$D_{\operatorname{qc}}(S^\prime_{\textrm{Zar}})$ of bounded complexes with coherent cohomology
sheaves which vanish on $S^\prime \setminus |p|^{-1}(T)$. Likewise, denote by
$\mathcal{B}_{\textrm{Zar}}$ the full subcategory of $D_{\operatorname{qc}}(S_{\textrm{Zar}})$ of
bounded complexes with coherent cohomology sheaves which vanish on $S \setminus T$. Then
$\mathbf{R}p_{\textrm{Zar},\ast}$ induces an exact functor from the Verdier quotient of
$\mathcal{A}_{\textrm{Zar}}$ by its objects $B$ with $\mathbf{R}p_{\textrm{Zar},\ast}B = 0$ to
$\mathcal{B}_{\textrm{Zar}}$." -/
theorem lem_spaces_unit_sites_functor : (schemeQuotientPush f T).IsTriangulated ∧
    Nonempty ((schemeSupportedKernel f T).trW.Q ⋙ schemeQuotientPush f T ≅
      schemeSupportedPush f T) := by
  sorry

/-- **Lemma 2.14** (`lem:spaces-unit-sites`): for a proper morphism `f : Y ⟶ X` of Noetherian
schemes and a closed subset `T`, the functor induced by `Rf_{Zar,*}` on the Verdier quotient is
full, faithful, essentially surjective, or has dense image, if and only if `Φ^T_f` has the same
property.
The space `X` is Noetherian, the morphism of spaces proper, and `T` closed in `|X|`, so that `Φ^T_f`
is defined.

Source statement: "This functor is full, faithful, essentially surjective, or has dense image (see
[Definition 3.2]) if, and only if, $\Phi^T_p$ has the same property." -/
theorem lem_spaces_unit_sites :
    ∃ (hX : IsNoetherianSpace (schemeSpace X)) (hf : IsProperHom (schemeSpaceMap f))
      (hT : IsClosed (closedPts X T)),
    let Φ := quotientPush (schemeSpaceMap f) hX hf hT
    ((schemeQuotientPush f T).Full ↔ Φ.Full) ∧ ((schemeQuotientPush f T).Faithful ↔ Φ.Faithful) ∧
      ((schemeQuotientPush f T).EssSurj ↔ Φ.EssSurj) ∧
      ((schemeQuotientPush f T).HasRetractDenseImage ↔ Φ.HasRetractDenseImage) := by
  sorry

end ZariskiQuotient

section HomBaseChange

open AlgebraicGeometry.BigFppfOver
open TensorProduct

variable {U U' : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsAffine ((toScheme B S hS).obj U')] {Y Y' : AlgebraicSpaces B S hS} (g : U' ⟶ U)
  (f : Y ⟶ Affine.space U) (f' : Y' ⟶ Affine.space U') (q : Y' ⟶ Y)

/-- **Lemma 2.15** (`lem:limits-flat`): let `f : Y ⟶ Spec R` be a morphism from a Noetherian
algebraic space, `R → R'` a flat ring homomorphism and `q : Y' ⟶ Y` the projection from the fibre
product with `Spec R'`.  For `A ∈ D^-_coh(Y)` and a bounded below object `C` of `D_qc(Y)`, the rule
`r ⊗ φ ↦ r • Lq^*φ` is an isomorphism `R' ⊗_R Hom(A, C) ≅ Hom(Lq^*A, Lq^*C)` of `R'`-modules.

Source statement: Let $R$ be a Noetherian ring and $f\colon Y \to \operatorname{Spec}(R)$ a
morphism from a Noetherian algebraic space. [...] Pick $B \in D^-_{\operatorname{coh}}(Y)$ and a
bounded below object $D$ of $D_{\operatorname{qc}}(Y)$. Let $R \to R^\prime$ be a flat ring
homomorphism and
$q\colon Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(R^\prime) \to Y$ the projection. Then
the map $\operatorname{Hom}_{D(Y)}(B,D) \otimes_R R^\prime \to
\operatorname{Hom}(\mathbf{L}q^\ast B, \mathbf{L}q^\ast D)$, given by the rule
$\varphi \otimes r \mapsto r \cdot \mathbf{L}q^\ast\varphi$, is an isomorphism of
$R^\prime$-modules.

The ring `R` need not be Noetherian here, and the two factors of the tensor product are written in
the other order. -/
theorem lem_limits_flat (hY : IsNoetherianSpace Y)
    (hρ : (representedAffineCommRingCatHom B S hS g).hom.Flat)
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) :
    letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
    letI := linear f
    letI := linear f'
    ∃ e : Γ((toScheme B S hS).obj U', ⊤) ⊗[Γ((toScheme B S hS).obj U, ⊤)] (A ⟶ C)
        ≃ₗ[Γ((toScheme B S hS).obj U', ⊤)] ((pull q).obj A ⟶ (pull q).obj C),
      ∀ r φ, e (r ⊗ₜ φ) = r • (pull q).map φ := by
  sorry

variable {g f f' q}

/-- **Lemma 2.15** (`lem:limits-hom`): let `f : Y ⟶ Spec R` be a morphism from a Noetherian
algebraic space, `M ⊆ R` a multiplicative subset and `q : Y' ⟶ Y` the projection from the fibre
product with `Spec M⁻¹R`.  For `A ∈ D^-_coh(Y)` and a bounded below object `C` of `D_qc(Y)`, the map
`φ ↦ Lq^*φ` from `Hom(A, C)` to `Hom(Lq^*A, Lq^*C)` is a localization at `M`.

Source statement: Let $B$ and $D$ be as in \eqref{lem:limits-flat}, $S \subseteq R$ a multiplicative
subset, and $q\colon Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(S^{-1}R) \to Y$ the
projection. Then the pullback along $q$ induces an isomorphism
$S^{-1}\operatorname{Hom}_{D(Y)}(B,D) \cong
\operatorname{Hom}(\mathbf{L}q^\ast B, \mathbf{L}q^\ast D)$. [...]

Mathlib's `IsLocalizedModule` says that the induced map from the localized module is bijective.  The
ring `M⁻¹R` is any localization of `R` at `M`.  The other claims of this part are
stated below. -/
theorem lem_limits_hom (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) :
    letI := linear f
    letI := linear f'
    letI := Module.compHom ((pull q).obj A ⟶ (pull q).obj C)
      (representedAffineCommRingCatHom B S hS g).hom
    ∃ ℓ : (A ⟶ C) →ₗ[Γ((toScheme B S hS).obj U, ⊤)] ((pull q).obj A ⟶ (pull q).obj C),
      (∀ φ, ℓ φ = (pull q).map φ) ∧ IsLocalizedModule M ℓ := by
  sorry

/-- **Lemma 2.15** (`lem:limits-hom`), (surjectivity): for every morphism `ψ : Lq^*A ⟶ Lq^*C` there
are `u ∈ M` and `φ : A ⟶ C` with `u • ψ = Lq^*φ`.

Source statement: Let $B$ and $D$ be as in \eqref{lem:limits-flat}, $S \subseteq R$ a multiplicative
subset, and $q\colon Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(S^{-1}R) \to Y$ the
projection. [...] In particular, for every morphism
$\psi\colon \mathbf{L}q^\ast B \to \mathbf{L}q^\ast D$, there exist $u \in S$ and
$\varphi\colon B \to D$ with $u \cdot \psi = \mathbf{L}q^\ast\varphi$. -/
theorem lem_limits_hom_surjectivity (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C)
    (ψ : (pull q).obj A ⟶ (pull q).obj C) :
    letI := linear f'
    ∃ u ∈ M, ∃ φ : A ⟶ C,
      (representedAffineCommRingCatHom B S hS g).hom u • ψ = (pull q).map φ := by
  sorry

/-- **Lemma 2.15** (`lem:limits-hom`), (injectivity): if `φ : A ⟶ C` satisfies `Lq^*φ = 0`, then
`s • φ = 0` for some `s ∈ M`.

Source statement: Let $B$ and $D$ be as in \eqref{lem:limits-flat}, $S \subseteq R$ a multiplicative
subset, and $q\colon Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(S^{-1}R) \to Y$ the
projection. [...] Moreover, if $\varphi\colon B \to D$ satisfies
$\mathbf{L}q^\ast\varphi = 0$, then $s \cdot \varphi = 0$ for some $s \in S$. -/
theorem lem_limits_hom_injectivity (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) {φ : A ⟶ C}
    (hφ : (pull q).map φ = 0) :
    letI := linear f
    ∃ s ∈ M, s • φ = 0 := by
  sorry

/-- **Lemma 2.15** (`lem:limits-hom`), (open subspace): if `R'` is the localization of `R` at the
powers of `s`, then the projection `q : Y' ⟶ Y` is an open immersion with image `|f|⁻¹(D(s))`, where
`D(s)` is the complement of `V(s)`.

Source statement: [...] If $S = \{ s^n : n \geq 0 \}$ for some $s \in R$, then $q$ is the inclusion
of the open subspace $Y \times_{\operatorname{Spec}(R)} D(s)$ of $Y$. In this case,
$\mathbf{L}q^\ast$ is the restriction to it. The underlying set of this open subspace is
$|f|^{-1}(D(s))$.

The restriction to an open subspace is by definition the derived pullback along its inclusion. -/
theorem lem_limits_hom_open_subspace (s : Γ((toScheme B S hS).obj U, ⊤))
    (h : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization.Away s Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) :
    IsOpenImmersion B S hS q.hom ∧
      Set.range (ptsMap q) = ptsMap f ⁻¹' (Affine.zeroLocusPoints U (Ideal.span {s}))ᶜ := by
  sorry

end HomBaseChange

section Limits

open AlgebraicGeometry.BigFppfOver CategoryTheory.PullbackData

variable {U : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS}

/-- **Lemma 2.15** (`lem:limits-descent`), (a): let `f : Y ⟶ Spec R` be a morphism of finite type
from a Noetherian algebraic space to a Noetherian affine scheme, and `T` a directed system of
Noetherian affine schemes `Spec R_j` over `Spec R` with flat transition maps, whose vertex is the
spectrum of `R_∞ = colim R_j`.  For `A, C ∈ D^b_coh(Y_i)`, the pullbacks exhibit the morphisms
between the pullbacks of `A` and `C` to `Y_∞` as the filtered colimit, over `j ≥ i`, of the
morphisms between their pullbacks to `Y_j`.

Source statement: Suppose that $f$ is of finite type. Let $(R_\lambda)_{\lambda \in \Lambda}$ be a
system of Noetherian $R$-algebras with flat transition maps, indexed by a directed preordered set
$\Lambda$, such that $R_\infty := \operatorname{colim}_\lambda R_\lambda$ is Noetherian. [...]
For $\lambda \in \Lambda$ and $B, D \in D^b_{\operatorname{coh}}(Y_\lambda)$, the pullbacks induce a
bijection $\operatorname{colim}_{\mu \geq \lambda} \operatorname{Hom}_{D(Y_\mu)}(\mathbf{L}
p_{\lambda\mu}^\ast B, \mathbf{L}p_{\lambda\mu}^\ast D) \to \operatorname{Hom}_{D(Y_\infty)}
(\mathbf{L}p_{\lambda\infty}^\ast B, \mathbf{L}p_{\lambda\infty}^\ast D)$.

The assumption that `R_∞` is Noetherian is not needed.  The hypothesis `hT₀` says that `T` is a
functor, and `hT` that `R_∞` is the colimit of the `R_j`. -/
theorem lem_limits_descent_hom [IsAffine ((toScheme B S hS).obj U)]
    [IsLocallyNoetherian ((toScheme B S hS).obj U)] {J : Type*} [Preorder J]
    [IsDirectedOrder J] (T : LimitSystem U J)
    (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
    [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
    [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
    [IsAffine ((toScheme B S hS).obj T.limit)]
    (hT : DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hflat : ∀ i j (h : i ≤ j), (representedAffineCommRingCatHom B S hS (T.transition h)).hom.Flat)
    (hY : IsNoetherianSpace Y) (f : Y ⟶ Affine.space U) (hf : IsFiniteType B S hS f.hom) (i : J)
    {A C : D B S hS ((baseChangeSystem f T).stage i)} (hA : DbCoh _ A) (hC : DbCoh _ C) :
    ((baseChangeSystem f T).above i).IsColim
      (DerivedPullbackComposition.canonical B S hS).toPullbackData A C := by
  sorry

/-- **Lemma 2.15** (`lem:limits-descent`), (b): let `f : Y ⟶ Spec R` be a morphism of finite type
from a Noetherian algebraic space to a Noetherian affine scheme, and `T` a directed system of
Noetherian affine schemes `Spec R_j` over `Spec R`, whose vertex is the spectrum of the Noetherian
ring `R_∞ = colim R_j`.  Every coherent module on `Y_∞` is isomorphic to the pullback of a coherent
module on some `Y_j`.

Source statement: For every coherent $\mathcal{O}_{Y_\infty}$-module $\mathcal{F}$, there exist
$\mu \in \Lambda$ and a coherent $\mathcal{O}_{Y_\mu}$-module $\mathcal{G}$ with
$\mathcal{F} \cong p_{\mu\infty}^\ast\mathcal{G}$.

The transition maps need not be flat.  This is part of Tag 07V7
(`AlgebraicGeometry.Space.finitePresentationModule_isColimit_of_isLimit`). -/
theorem lem_limits_descent_module {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (T : LimitSystem U J) (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
    [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))] [IsAffine ((toScheme B S hS).obj T.limit)]
    (f : Y ⟶ Affine.space U) [IsAffine ((toScheme B S hS).obj U)]
    [IsLocallyNoetherian ((toScheme B S hS).obj U)]
    [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
    [IsLocallyNoetherian ((toScheme B S hS).obj T.limit)]
    (hT : DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hY : IsNoetherianSpace Y) (hf : IsFiniteType B S hS f.hom)
    {F : Space.Modules.{u, u} B S hS (baseChangeSystem f T).limit.1 (baseChangeSystem f T).limit.2}
    (hF : coh _ F) :
    ∃ (j : J) (G : Space.Modules.{u, u} B S hS ((baseChangeSystem f T).stage j).1
      ((baseChangeSystem f T).stage j).2), coh _ G ∧
        Nonempty (F ≅ (modulePullback B S hS ((baseChangeSystem f T).proj j)).obj G) := by
  sorry

/-- **Lemma 2.15** (`lem:limits-descent`), (c): let `f : Y ⟶ Spec R` be a morphism of
finite type from a Noetherian algebraic space to a Noetherian affine scheme, and `T` a directed
system of Noetherian affine schemes `Spec R_j` over `Spec R` with flat transition maps, whose vertex
is the spectrum of the Noetherian ring `R_∞ = colim R_j`.  Every object of `D^b_coh(Y_∞)` is
isomorphic to the derived pullback of an object of `D^b_coh(Y_j)` for some `j`.

Source statement: "For every $E \in D^b_{\operatorname{coh}}(Y_\infty)$, there exist
$\mu \in \Lambda$ and $C \in D^b_{\operatorname{coh}}(Y_\mu)$ with
$E \cong \mathbf{L}p_{\mu\infty}^\ast C$." -/
theorem lem_limits_descent_object {J : Type u} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    [IsAffine ((toScheme B S hS).obj U)] [IsLocallyNoetherian ((toScheme B S hS).obj U)]
    (f : Y ⟶ Affine.space U) (T : LimitSystem U J) (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
    [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
    [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
    [IsAffine ((toScheme B S hS).obj T.limit)]
    (hT : DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hflat : ∀ i j (h : i ≤ j), (representedAffineCommRingCatHom B S hS (T.transition h)).hom.Flat)
    (hY : IsNoetherianSpace Y) (hf : IsFiniteType B S hS f.hom)
    [IsLocallyNoetherian ((toScheme B S hS).obj T.limit)]
    {E : D B S hS (baseChangeSystem f T).limit} (hE : DbCoh _ E) :
    ∃ (j : J) (C : D B S hS ((baseChangeSystem f T).stage j)), DbCoh _ C ∧
      Nonempty (E ≅ (pull ((baseChangeSystem f T).proj j)).obj C) := by
  sorry

end Limits

section Koszul

open AlgebraicGeometry.BigFppfOver

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) (f : Y ⟶ Affine.space U)

/-- **Lemma 2.16** (`lem:koszul`), (1), first assertion: for `C ∈ D^b_coh(Y)` and `n ≥ 1` the
complexes `Lf^*K_n ⊗^L C` and `Lf^*K_n^∨ ⊗^L C` are bounded coherent and supported in the preimage
of `V(x₁, …, x_q)`.

Source statement: "Let $R$ be a Noetherian ring and $x_1, \ldots, x_q \in R$. Set
$T := V(x_1, \ldots, x_q) \subseteq \operatorname{Spec}(R)$. Suppose
$f\colon Y \to \operatorname{Spec}(R)$ is a morphism from a Noetherian algebraic space. [...] Pick
$B \in D^b_{\operatorname{coh}}(Y)$. Then the objects
$\mathbf{L}f^\ast K_n \otimes^{\mathbf{L}} B$ and
$\mathbf{L}f^\ast K_n^\vee \otimes^{\mathbf{L}} B$ lie in
$D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ for every $n \geq 1$."

Here `K_n = K(x₁ⁿ) ⊗^L ⋯ ⊗^L K(x_qⁿ)` and `K_n^∨ = K(x₁ⁿ)[-1] ⊗^L ⋯ ⊗^L K(x_qⁿ)[-1]` are formed with
the derived tensor product of `D(R)`; `K_n` is represented by the Koszul complex of `x₁ⁿ, …, x_qⁿ`
(`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`).  The ring `R` need not be Noetherian. -/
theorem lem_koszul_split_coherence_and_supports (hY : IsNoetherianSpace Y) {C : D B S hS Y}
    (hC : DbCoh Y C)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {n : ℕ} (hn : 1 ≤ n) :
    DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x}))
        (((tensor Y).obj ((pullAffine f).obj
          (DerivedCategory.Koszul.obj (x.map (· ^ n))))).obj C) ∧
      DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x}))
        (((tensor Y).obj ((pullAffine f).obj
          (DerivedCategory.Koszul.dualObj (x.map (· ^ n))))).obj C) := by
  sorry

/-- **Lemma 2.16** (`lem:koszul`), (1), second assertion: if `C ∈ D^b_coh(Y)` is supported in the
preimage of `V(x₁, …, x_q)`, then for all large `n` the morphism `ι_C : C ⟶ Lf^*K_n ⊗^L C` is a
split monomorphism and `π_C : Lf^*K_n^∨ ⊗^L C ⟶ C` is a split epimorphism.

Source statement: "Moreover, if $B$ is supported in $|f|^{-1}(T)$, then there exists an integer
$n_0$ such that, for all $n \geq n_0$, the morphism $\iota_B\colon B \to \mathbf{L}f^\ast K_n
\otimes^{\mathbf{L}} B$ is a split monomorphism and $\pi_B\colon \mathbf{L}f^\ast K_n^\vee
\otimes^{\mathbf{L}} B \to B$ is a split epimorphism."

Here `K_n` and `K_n^∨` are formed with the derived tensor product of `D(R)`; `K_n` is represented by
the Koszul complex (`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`).  The ring `R`
need not be Noetherian. -/
theorem lem_koszul_split (hY : IsNoetherianSpace Y)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {C : D B S hS Y}
    (hC : DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x})) C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSplitMono ((koszulι f (x.map (· ^ n))).app C) ∧
      IsSplitEpi ((koszulπ f (x.map (· ^ n))).app C) := by
  sorry

/-- **Lemma 2.16** (`lem:koszul`), (2): let `C ∈ D^b_coh(Y)` be supported in the preimage of
`V(x₁, …, x_q)`.  There is `n₀` such that for all `n ≥ n₀` the splittings of (1) hold, and for every
`E ∈ D(Y)` each morphism `C ⟶ E` factors through `π_E` and each morphism `E ⟶ C` through `ι_E`.

Source statement: "Let $B \in D^b_{\operatorname{coh}}(Y)$ be supported in $|f|^{-1}(T)$ and $n_0$
as in \eqref{lem:koszul-split}. Pick $C \in D(Y)$ and $n \geq n_0$. Then every morphism $B \to C$
factors through $\pi_C$, and every morphism $C \to B$ factors through $\iota_C$."

Here `K_n` and `K_n^∨` are formed with the derived tensor product of `D(R)`; `K_n` is represented by
the Koszul complex (`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`).  The
factorizations hold for each `n` for which the splittings hold
(`DCAG.DirectImageLocalization.exists_eq_comp_koszulπ_and_exists_eq_koszulι_comp`).  The
ring `R` need not be Noetherian. -/
theorem lem_koszul_factor (hY : IsNoetherianSpace Y)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {C : D B S hS Y}
    (hC : DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x})) C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (IsSplitMono ((koszulι f (x.map (· ^ n))).app C) ∧
        IsSplitEpi ((koszulπ f (x.map (· ^ n))).app C)) ∧
      ∀ E : D B S hS Y, (∀ u : C ⟶ E, ∃ v, u = v ≫ (koszulπ f (x.map (· ^ n))).app E) ∧
        ∀ u : E ⟶ C, ∃ v, u = (koszulι f (x.map (· ^ n))).app E ≫ v := by
  sorry

/-- **Lemma 2.16** (`lem:koszul`), (3): let `g : Y' ⟶ Y` be quasi-compact and quasi-separated.  For
`P` one of `K_n` and `K_n^∨` there is an isomorphism `Rg_*(L(f ∘ g)^*P ⊗^L M) ≅ Lf^*P ⊗^L Rg_*M`,
natural in `M ∈ D_qc(Y')`.  These isomorphisms identify `Rg_*(ι_M)` with `ι_{Rg_*M}` and `Rg_*(π_M)`
with `π_{Rg_*M}`.

Source statement: "Let $g\colon Y^\prime \to Y$ be a quasi-compact quasi-separated morphism of
algebraic spaces and $P$ one of $K_n$ and $K_n^\vee$. We form $\iota$ and $\pi$ on $Y^\prime$ with
respect to $f \circ g$. Pick $M \in D_{\operatorname{qc}}(Y^\prime)$. Then there exists an
isomorphism $\mathbf{R}g_\ast(\mathbf{L}(f \circ g)^\ast P \otimes^{\mathbf{L}} M) \cong
\mathbf{L}f^\ast P \otimes^{\mathbf{L}} \mathbf{R}g_\ast M$ that is natural in $M$. These
isomorphisms identify $\mathbf{R}g_\ast(\iota_M)$ with $\iota_{\mathbf{R}g_\ast M}$ and
$\mathbf{R}g_\ast(\pi_M)$ with $\pi_{\mathbf{R}g_\ast M}$."

Here `K_n` and `K_n^∨` are formed with the derived tensor product of `D(R)`; `K_n` is represented by
the Koszul complex (`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`).  The statement is
for any sequence `x`; the printed one is that for `x₁ⁿ, …, x_qⁿ`.  Neither `R` nor `Y` need be
Noetherian. -/
theorem lem_koszul_projection (hg : IsQuasiCompact B S hS g.hom)
    (hg' : IsQuasiSeparated B S hS g.hom) (x : List Γ((toScheme B S hS).obj U, ⊤)) :
    (∃ e : (Dqc Y').ι ⋙ (tensor Y').obj ((pullAffine (g ≫ f)).obj
          (DerivedCategory.Koszul.obj x)) ⋙ push g ≅
        (Dqc Y').ι ⋙ push g ⋙ (tensor Y).obj ((pullAffine f).obj (DerivedCategory.Koszul.obj x)),
      ∀ M, (push g).map ((koszulι (g ≫ f) x).app M.obj) ≫ e.hom.app M =
        (koszulι f x).app ((push g).obj M.obj)) ∧
    ∃ e : (Dqc Y').ι ⋙ (tensor Y').obj ((pullAffine (g ≫ f)).obj
          (DerivedCategory.Koszul.dualObj x)) ⋙ push g ≅
        (Dqc Y').ι ⋙ push g ⋙
          (tensor Y).obj ((pullAffine f).obj (DerivedCategory.Koszul.dualObj x)),
      ∀ M, e.hom.app M ≫ (koszulπ f x).app ((push g).obj M.obj) =
        (push g).map ((koszulπ (g ≫ f) x).app M.obj) := by
  sorry

end Koszul

section RetractClosure

/-- **Lemma 3.3** (`lem:summand`), (1): the direct summands of the objects of a triangulated
subcategory `P` form the smallest thick subcategory containing `P` ([Stacks, Tag 05RK],
AxiomMath's
`CategoryTheory.ObjectProperty.kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel`).

Source statement: "Let $\mathcal{E}$ be a triangulated subcategory of a triangulated category
$\mathcal{B}$. [...] The direct summands of the objects of $\mathcal{E}$ form the smallest thick
subcategory of $\mathcal{B}$ containing $\mathcal{E}$." -/
theorem lem_summand_thick
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
    [IsTriangulated C] [P.IsTriangulated] :
    IsLeast {T : ObjectProperty C | T.IsTriangulated ∧ T.IsStableUnderRetracts ∧ P ≤ T}
      P.retractClosure := by
  sorry

/-- **Lemma 3.3** (`lem:summand`), the last claim of (1): a triangulated subcategory `P` is dense if
and only if the smallest thick subcategory `T` containing `P` is everything.

Source statement: "In particular, $\mathcal{E}$ is dense if, and only if, this thick subcategory is
$\mathcal{B}$." -/
theorem lem_summand_thick_density
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
    [IsTriangulated C] [P.IsTriangulated]
    {T : ObjectProperty C}
    (hT : IsLeast {T : ObjectProperty C | T.IsTriangulated ∧ T.IsStableUnderRetracts ∧ P ≤ T} T) :
    P.IsRetractDense ↔ T = ⊤ := by
  sorry

/-- **Lemma 3.3** (`lem:summand`), (2): if `X ⊞ Y` lies in a triangulated subcategory `P`, then so
does `X ⊞ X⟦1⟧`, the cone of the endomorphism `0 ⊞ 𝟙` of `X ⊞ Y`.

Source statement: "Let $b$ and $b^\prime$ be objects of $\mathcal{B}$ with $b \oplus b^\prime \in
\mathcal{E}$. Then $b \oplus b[1] \in \mathcal{E}$." -/
theorem lem_summand_dense
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P : ObjectProperty C} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {X Y : C} (h : P (X ⊞ Y)) : P (X ⊞ X⟦(1 : ℤ)⟧) := by
  sorry

/-- **Lemma 3.3** (`lem:summand`), the last claim of (2): if a triangulated subcategory `P` is
dense, then it contains `X ⊞ X⟦1⟧` for every object `X`.

Source statement: "In particular, if $\mathcal{E}$ is dense, then $b \oplus b[1] \in \mathcal{E}$
for every object $b$ of $\mathcal{B}$." -/
theorem lem_summand_dense_density
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P : ObjectProperty C} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : P.IsRetractDense) (X : C) :
    P (X ⊞ X⟦(1 : ℤ)⟧) := by
  sorry

end RetractClosure

section Glue

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
  {A : ObjectProperty C} [A.IsTriangulated]

/-- **Lemma 3.4** (`lem:glue`): let `F : C ⥤ D` be an exact functor, and let `A` and `A'` be
triangulated subcategories of `C` and `D`.  Suppose that `F` is bijective on the morphisms from and
to the objects of `A` (i), that a functor `G : C/A ⥤ D/A'` induced by `F` is full (ii), and that the
objects of `A'` are direct summands of objects `F(T)` with `T` in `A` (iii).  Then `F` is full.

Source statement: "Let $\Psi\colon \mathcal{Q} \to \mathcal{D}$ be an exact functor of triangulated
categories. Consider strictly full triangulated subcategories $\mathcal{Q}_0 \subseteq \mathcal{Q}$
and $\mathcal{D}_0 \subseteq \mathcal{D}$ such that $\Psi(\mathcal{Q}_0) \subseteq \mathcal{D}_0$.
Suppose that the following conditions hold: (i) for all $t \in \mathcal{Q}_0$ and $q \in
\mathcal{Q}$, the maps $\operatorname{Hom}(t, q) \to \operatorname{Hom}(\Psi t, \Psi q)$ and
$\operatorname{Hom}(q, t) \to \operatorname{Hom}(\Psi q, \Psi t)$ are bijective; (ii) the functor
$\mathcal{Q}/\mathcal{Q}_0 \to \mathcal{D}/\mathcal{D}_0$ induced by $\Psi$ is full; (iii) the
objects of $\mathcal{D}_0$ are direct summands of objects $\Psi(t)$ with $t \in \mathcal{Q}_0$. Then
$\Psi$ is full."
The induced functor is any `G` with `q ⋙ G ≅ F ⋙ q'`.  The inclusion $\Psi(\mathcal{Q}_0) \subseteq
\mathcal{D}_0$ follows, up to direct summands, from the existence of `G`. -/
theorem lem_glue
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D] {A' : ObjectProperty D}
    [A'.IsTriangulated] (q : C ⥤ C') [q.IsLocalization A.trW] (q' : D ⥤ D')
    [q'.IsLocalization A'.trW] [Preadditive D'] [q'.Additive] (G : C' ⥤ D') (α : q ⋙ G ≅ F ⋙ q')
    [G.Full]
    (hA : ∀ T, A T → ∀ Y, Function.Bijective (F.map : (T ⟶ Y) → (F.obj T ⟶ F.obj Y)))
    (hA' : ∀ T, A T → ∀ X, Function.Bijective (F.map : (X ⟶ T) → (F.obj X ⟶ F.obj T)))
    (h : A' ≤ (A.map F).retractClosure) : F.Full := by
  sorry

/-- **Lemma 3.4** (`lem:glue`), the last claim: if in addition `F` sends no nonzero object to zero,
then it is fully faithful.

Source statement: "Moreover, if $\Psi$ kills no nonzero object, then $\Psi$ is fully faithful." -/
theorem lem_glue_faithful
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D] {A' : ObjectProperty D}
    [A'.IsTriangulated] (q : C ⥤ C') [q.IsLocalization A.trW] (q' : D ⥤ D')
    [q'.IsLocalization A'.trW] [Preadditive D'] [q'.Additive] (G : C' ⥤ D') (α : q ⋙ G ≅ F ⋙ q')
    [G.Full]
    (hA : ∀ T, A T → ∀ Y, Function.Bijective (F.map : (T ⟶ Y) → (F.obj T ⟶ F.obj Y)))
    (hA' : ∀ T, A T → ∀ X, Function.Bijective (F.map : (X ⟶ T) → (F.obj X ⟶ F.obj T)))
    (h : A' ≤ (A.map F).retractClosure) (hF : F.kernel ≤ IsZero) : F.Full ∧ F.Faithful := by
  sorry

end Glue

section IntegralSpace

variable {W : AlgebraicSpaces B S hS} {η : Pts W} {T : BigFppfOver B S hS}
  {j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ W}

/-- **Lemma 3.6 (1)** (`lem:triangulated-integral-affine`), the affine neighbourhoods: every open
set `U` of points of an integral Noetherian algebraic space `W` which contains the generic point `η`
contains the points of an open subspace of `W` which is an affine scheme and contains `η`.

Source statement: "An open subspace of $W$ containing $\eta$ always contains an open subspace
$W_0 = \operatorname{Spec}(A)$ of $W$ which is an affine scheme and contains $\eta$." -/
theorem lem_triangulated_integral_affine_neighbourhood (hW : IsNoetherianSpace W)
    (hη : IsGenericPoint η Set.univ) {U : Set (Pts W)} (hU : IsOpen U) (hηU : η ∈ U) :
    ∃ (T : BigFppfOver B S hS) (j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ W),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsOpenImmersion B S hS j.hom ∧
        η ∈ Set.range (ptsMap j) ∧ Set.range (ptsMap j) ⊆ U := by
  sorry

/-- **Lemma 3.6 (1)** (`lem:triangulated-integral-affine`), the rings: the ring of an open subspace
of an integral Noetherian algebraic space `W` which is an affine scheme and contains the generic
point of `W` is a Noetherian domain.

Source statement: "For every such $W_0$, the ring $A$ is a Noetherian domain with fraction field
$\kappa(\eta)$." -/
theorem lem_triangulated_integral_affine (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1)
    (hj : IsOpenImmersion B S hS j.hom) (hηj : η ∈ Set.range (ptsMap j))
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) ∧
      IsDomain Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) := by
  sorry

/-- **Lemma 3.6 (1)** (`lem:triangulated-integral-affine`), the fraction field: let `W` be an
integral Noetherian algebraic space, `T` an affine scheme and an open subspace of `W` which contains
the generic point `η`, and `Spec κ ⟶ W` a monomorphism representing `η`. Then `Spec κ ⟶ W` factors
through `T`, and `κ` is by this factorization the fraction field of the ring of `T`.

Source statement: "For every such $W_0$, the ring $A$ is a Noetherian domain with fraction field
$\kappa(\eta)$." -/
theorem lem_triangulated_integral_affine_fraction_field (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1)
    (hη : IsGenericPoint η Set.univ) (hj : IsOpenImmersion B S hS j.hom)
    (hηj : η ∈ Set.range (ptsMap j))
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    {x : Representative W} (hx : x.Represents η) [Mono x.hom.hom] :
    ∃ (g : x.siteObject B S hS W.1 ⟶ T)
      (φ : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* x.carrier),
      yoneda.map g ≫ j.hom = x.hom.hom ∧
      (BigFppfOver.toScheme B S hS).map g ≫ ((BigFppfOver.toScheme B S hS).obj T).isoSpec.hom =
        Spec.map (CommRingCat.ofHom φ) ∧
      @IsFractionRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) _ x.carrier _ φ.toAlgebra := by
  sorry

/-- **Lemma 3.6 (1)** (`lem:triangulated-integral-affine`), flatness: a monomorphism `Spec κ ⟶ W`
representing the generic point of an integral Noetherian algebraic space `W` is flat.

Source statement: "Moreover, the morphism $\operatorname{Spec}(\kappa(\eta)) \to W$ is flat." -/
theorem lem_triangulated_integral_affine_flat (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1)
    (hη : IsGenericPoint η Set.univ)
    {x : Representative W} (hx : x.Represents η)
    [Mono x.hom.hom] : IsFlatHom x.hom := by
  sorry

/-- **Lemma 3.6 (2)** (`lem:triangulated-integral-ideal`), the support of the ideal: a nonzero
quasi-coherent sheaf of ideals on an integral Noetherian algebraic space `W` has support `|W|`
(AxiomMath's `AlgebraicGeometry.Space.supportOfSheaf_quasicoherentIdeal_eq_univ`).

Source statement: "Let $\mathcal{I} \subseteq \mathcal{O}_W$ be a nonzero ideal. Then
$\operatorname{Supp}(\mathcal{I}) = |W|$ [...]." -/
theorem lem_triangulated_integral_ideal (hWi : IsIntegralSpace B S hS W.1)
    {I : QuasicoherentIdeals B S hS W} (hI : I.1 ≠ ⊥) (hW : IsNoetherianSpace W) :
    moduleSupportSet B S hS W I.1.toSheafOfModules = Set.univ := by
  sorry

/-- **Lemma 3.6 (2)** (`lem:triangulated-integral-ideal`), the support of the quotient: for a
nonzero quasi-coherent sheaf of ideals `I` on an integral Noetherian algebraic space `W`, the
support of `𝒪_W / I` does not contain the generic point.  On an affine open neighbourhood `Spec A`
of the generic point `I` has a nonzero section `s`, and `𝒪_W / I` vanishes on `D(s)`.

Source statement: "Let $\mathcal{I} \subseteq \mathcal{O}_W$ be a nonzero ideal. Then [...]
$\eta \not\in \operatorname{Supp}(\mathcal{O}_W/\mathcal{I})$." -/
theorem lem_triangulated_integral_ideal_quotient (hWi : IsIntegralSpace B S hS W.1)
    {I : QuasicoherentIdeals B S hS W} (hI : I.1 ≠ ⊥) (hW : IsNoetherianSpace W) {η : Pts W}
    (hη : IsGenericPoint η Set.univ) : η ∉ moduleSupportSet B S hS W
      (cokernel (C := Space.Modules.{u, u} B S hS W.1 W.2) I.1.ι) := by
  sorry

end IntegralSpace

section ClosedPoint

variable {k L : Type u} [Field k] [Field L] {hk : B.Contains (Spec (.of k))}
  {hL : B.Contains (Spec (.of L))} {σ : Spec (.of k) ⟶ S} {τ : Spec (.of L) ⟶ S}
  {P : AlgebraicSpaces B S hS} {f : P ⟶ fieldSpace hS hk σ} {p : fieldSpace hS hL τ ⟶ P}

/-- **Lemma 3.8 (1)** (`lem:triangulated-index-point-closed`), the finiteness: let `P` be a proper
algebraic space over a field `k`, given by `f : P ⟶ Spec k`, and let `p : Spec L ⟶ P` be a closed
immersion, where `L` is a field.  Then `L` is finite over `k` (Stacks, Tag 00FV).  It suffices that
`P` is locally of finite type over `k`.

Source statement: "Let $L$ be a field and $p\colon \operatorname{Spec}(L) \to P$ a closed immersion.
Then $L$ is finite over $\kappa$ [...]." -/
theorem lem_triangulated_index_point_closed_finite (hf : IsLocallyOfFiniteType B S hS f.hom)
    (hp : IsClosedImmersion B S hS p.hom) : (fieldSpaceRingHom (p ≫ f)).Finite := by
  sorry

/-- **Lemma 3.8 (1)** (`lem:triangulated-index-point-closed`), the higher cohomology: for a closed
immersion `p : Spec L ⟶ P` the cohomology of `p_* L` vanishes in all degrees `q ≠ 0`.  It is the
cohomology of `L` on `Spec L`, since `p` is affine (Stacks, Tag 0D2U).

Source statement: "[...] $\mathbf{R}\Gamma(P, p_\ast L)$ is the $\kappa$-vector space $L$ placed in
degree $0$." -/
theorem lem_triangulated_index_point_closed_higher_cohomology (hp : IsClosedImmersion B S hS p.hom)
    {q : ℕ} (hq : q ≠ 0) : IsZero (fieldCohomology f (structureSheafPushforward B S hS p) q) := by
  sorry

/-- **Lemma 3.8 (1)** (`lem:triangulated-index-point-closed`), degree `0`: for a closed immersion
`p : Spec L ⟶ P` the `k`-vector space `H^0(P, p_* L)` is `L`, on which `k` acts by the homomorphism
of the morphism `Spec L ⟶ P ⟶ Spec k`.  A complex of vector spaces is determined up to isomorphism
in the derived category by its cohomology, so this and the vanishing in the other degrees are
together the printed statement.

Source statement: "[...] $\mathbf{R}\Gamma(P, p_\ast L)$ is the $\kappa$-vector space $L$ placed in
degree $0$." -/
theorem lem_triangulated_index_point_closed [Algebra k L]
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    Nonempty (fieldCohomology f (structureSheafPushforward B S hS p) 0 ≃ₗ[k] L) := by
  sorry

/-- **Lemma 3.8 (1)** (`lem:triangulated-index-point-closed`), the Euler characteristic: for a
closed immersion `p : Spec L ⟶ P` the Euler characteristic of `p_* L` is the degree of `L` over `k`.

Source statement: "In particular, $\chi(P, p_\ast L) = [L : \kappa]$." -/
theorem lem_triangulated_index_point_closed_euler_characteristic [Algebra k L]
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    eulerChar f (structureSheafPushforward B S hS p) = Module.finrank k L := by
  sorry

/-- **Lemma 3.8 (2)** (`lem:triangulated-index-point-nonempty`), the closed point: a nonempty proper
algebraic space `P` over a field has a closed point (Stacks, Tag 005E).

Source statement: "Suppose that $P$ is nonempty. Then $P$ has a closed point $y$." -/
theorem lem_triangulated_index_point_nonempty_closed_point [Nonempty (Pts P)] (hf : IsProperHom f) :
    ∃ y : Pts P, IsClosedPt y := by
  sorry

/-- **Lemma 3.8 (2)** (`lem:triangulated-index-point-nonempty`), the residue field: let `y` be a
closed point of a proper algebraic space `P` over a field `k`, and let `Spec κ ⟶ P` be a
monomorphism that represents `y`, so that `κ` is the residue field of `P` at `y`.  Then `Spec κ ⟶ P`
is a closed immersion (Stacks, Tag 0AHB), and `κ` is finite over `k`.

Source statement: "The morphism $\operatorname{Spec}(\kappa(y)) \to P$ is a closed immersion and
$\kappa(y)$ is finite over $\kappa$." -/
theorem lem_triangulated_index_point_nonempty_residue_field (hf : IsProperHom f) {y : Pts P}
    (hy : IsClosedPt y) {x : Representative P} (hx : x.Represents y) [hm : Mono x.hom.hom] :
    IsClosedImmersion B S hS x.hom.hom ∧
      (fieldSpaceRingHom (hL := x.contained) (τ := x.toBase) (x.hom ≫ f)).Finite := by
  sorry

/-- **Lemma 3.8 (2)** (`lem:triangulated-index-point-nonempty`), the index: the index of a nonempty
proper algebraic space over a field is at least `1`.

Source statement: "Moreover, $d(P) \geq 1$." -/
theorem lem_triangulated_index_point_nonempty [Nonempty (Pts P)]
    (hf : IsProperHom f) : 1 ≤ eulerIndex f := by
  sorry

/-- **Lemma 3.8 (3)** (`lem:triangulated-index-point-rational`): the index of a proper algebraic
space `P` over a field `k` with a `k`-rational point, that is with a section of `P ⟶ Spec k`, is
`1`.

Source statement: "If $P$ has a $\kappa$-rational point, then $d(P) = 1$." -/
theorem lem_triangulated_index_point_rational (hf : IsProperHom f) (s : fieldSpace hS hk σ ⟶ P)
    (hs : s ≫ f = 𝟙 _) : eulerIndex f = 1 := by
  sorry

end ClosedPoint

/-- **Lemma 3.10** (`lem:triangulated-generic-pushforward`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces and `i : W ⟶ X` an integral closed subspace with generic point `η`,
whose image in `X` is represented by a monomorphism `r : Spec κ ⟶ X`.  Let `F` be a coherent module
on the fibre `Y ×_X Spec κ`, with `n_q` the dimension of its `q`-th cohomology.  Then there are a
coherent module `G` on `Y` supported in the preimage of `W` and a closed subset `T ≠ |W|` of `|W|`
such that for every `q` the module `H^q(Rf_* G)` is the direct image of a coherent module `N` on `W`
and there are a coherent module `M` and morphisms `M ⟶ N` and `M ⟶ 𝒪_W^{n_q}` whose kernels and
cokernels are supported in `T`.  That the higher direct images are free on an open subspace is
AxiomMath's theorem on generic freeness, `AlgebraicGeometry.Space.exists_generic_basis` (Stacks,
Tag 07UQ).

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
Suppose $i\colon W \to X$ is an integral closed subspace with generic point $\eta$. Set
$x := |i|(\eta)$. Consider a coherent module $\mathcal{F}$ on
$Y \times_X \operatorname{Spec}(\kappa(x))$. For every integer $q$, set
$n_q := \dim_{\kappa(x)} H^q(Y \times_X \operatorname{Spec}(\kappa(x)), \mathcal{F})$. Then there
exist a coherent $\mathcal{O}_Y$-module $\mathcal{G}$ supported in $|f|^{-1}(|W|)$ and a closed
subset $S \subsetneq |W|$ with the following property. For every integer $q$, there exist coherent
$\mathcal{O}_W$-modules $\mathcal{N}_q$ and $\mathcal{M}_q$ and morphisms
$u_q\colon \mathcal{M}_q \to \mathcal{N}_q$ and
$v_q\colon \mathcal{M}_q \to \mathcal{O}_W^{\oplus n_q}$ such that
$\mathcal{H}^q(\mathbf{R}f_\ast\mathcal{G}) \cong i_\ast\mathcal{N}_q$ and the kernels and cokernels
of $u_q$ and $v_q$ are supported in $S$."
The cohomology `H^q` of modules is indexed by the natural numbers here; the last assertion is the
printed one for `q < 0`, where `n_q = 0` and all modules are zero. -/
theorem lem_triangulated_generic_pushforward {W : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) {f : Y ⟶ X}
    (hf : IsProperHom f) {i : W ⟶ X} (hi : IsClosedImmersion B S hS i.hom)
    (hWi : IsIntegralSpace B S hS W.1) {η : Pts W} (hη : IsGenericPoint η Set.univ)
    {r : Representative X} (hr : r.Represents (ptsMap i η)) [Mono r.hom.hom]
    {F : Space.Modules.{u, u} B S hS (pullback f r.hom).1 (pullback f r.hom).2}
    (hF : IsCoherent B S hS (pullback f r.hom).1 (pullback f r.hom).2 F) :
    ∃ (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (T : Set (Pts W)), IsCoherent B S hS Y.1 Y.2 G ∧
      supportedModules B S hS Y (ptsMap f ⁻¹' Set.range (ptsMap i)) G ∧
      IsClosed T ∧ T ≠ Set.univ ∧
      (∀ q : ℕ, ∃ (N M : Space.Modules.{u, u} B S hS W.1 W.2) (a : M ⟶ N)
        (b : M ⟶ ⨁ fun _ : Fin (Module.finrank r.carrier
          (fieldCohomology (pullback.snd f r.hom) F q)) ↦ SheafOfModules.unit _),
        IsCoherent B S hS W.1 W.2 N ∧ IsCoherent B S hS W.1 W.2 M ∧
        Nonempty ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj
          ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G)) ≅
            (modulePushforward B S hS i).obj N) ∧
        supportedModules B S hS W T (kernel a) ∧ supportedModules B S hS W T (cokernel a) ∧
        supportedModules B S hS W T (kernel b) ∧ supportedModules B S hS W T (cokernel b)) ∧
      ∀ q : ℤ, q < 0 → IsZero ((DerivedCategory.homologyFunctor _ q).obj
        ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G))) := by
  sorry

section DenseImage

attribute [local instance] pointTopology

/-- **Theorem 3.11** (`thm:index-dense`), (1): let `f : Y ⟶ X` be a proper morphism to a Noetherian
algebraic space and `Z` a closed subset of `|X|` in the image of `|Y|`.  Every triangulated
subcategory `P` of `D^b_{coh,Z}(X)` which contains `Rf_* A` for all `A` in `D^b_{coh,|f|⁻¹(Z)}(Y)`
is dense.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
Suppose $Z \subseteq |X|$ is a closed subset such that the fiber $Y \times_X
\operatorname{Spec}(\kappa(x))$ is nonempty for every $x \in Z$ (e.g. if $f$ is surjective). Denote
by $\mathcal{E}$ the smallest triangulated subcategory of $D^b_{\operatorname{coh},Z}(X)$ containing
$\mathbf{R}f_\ast B$ for every $B \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$. [...] The
subcategory $\mathcal{E}$ is dense in $D^b_{\operatorname{coh},Z}(X)$."

The smallest such subcategory is one of the `P`.  The fibre over `x` is nonempty if and only if `x`
lies in the image of `|Y|` (`nonempty_pts_pullback_iff_mem_range`).  The equivalent formulation with
thick subcategories is `eq_top_of_forall_supportedPush_of_isStableUnderRetracts`. -/
theorem thm_index_dense
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A)) (hZf : Z ⊆ Set.range (ptsMap f)) :
    P.IsRetractDense := by
  sorry

/-- **Theorem 3.11** (`thm:index-dense`), (1), the equivalent formulation: in the situation of
(1), a thick subcategory `P` of `D^b_{coh,Z}(X)` which contains
`Rf_* A` for all `A` in `D^b_{coh,|f|⁻¹(Z)}(Y)` is everything.  The two formulations are equivalent
by Lemma 3.3 (1) (`lem_summand_thick_density`).

Source statement: "Equivalently, the smallest thick subcategory of $D^b_{\operatorname{coh},Z}(X)$
containing $\mathbf{R}f_\ast D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$ is
$D^b_{\operatorname{coh},Z}(X)$." -/
theorem thm_index_dense_thick_subcategories
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A))
    [P.IsStableUnderRetracts]
    (hZf : Z ⊆ Set.range (ptsMap f)) : P = ⊤ := by
  sorry

/-- **Theorem 3.11** (`thm:index`), (2): let `f : Y ⟶ X` be a proper morphism to a Noetherian
algebraic space and `Z` a closed subset of `|X|` such that the fibre of `f` over every point of `Z`
has index `1`.  Every triangulated subcategory `P` of `D^b_{coh,Z}(X)`, closed under isomorphisms,
which contains `Rf_* A` for all `A` in `D^b_{coh,|f|⁻¹(Z)}(Y)` is everything.

Source statement: "If $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in Z$, then
$\mathcal{E} = D^b_{\operatorname{coh},Z}(X)$."

The smallest such subcategory is one of the `P`.  The assumption that the fibres are nonempty
follows from the one on the index, as the empty space has index `0`.  The subgroup of the
Grothendieck group attached to a dense subcategory is that of Thomason's Theorem 2.1
(`CategoryTheory.ObjectProperty.IsRetractDense.exists_addSubgroup`), and the formula for the class
of a complex is AxiomMath's theorem on Tag 0FCS. -/
theorem thm_index_part2
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A))
    [P.IsClosedUnderIsomorphisms]
    (h : ∀ x ∈ Z, HasFibreIndexOne f x) : P = ⊤ := by
  sorry

/-- **Corollary 3.12** (`cor:image`), the essential image: let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y` and `Z` a closed subset of `|X|` such that `Φ^Z_f`
is full.  Then its essential image is a dense triangulated subcategory of `D^b_{coh,Z}(X)`.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces
satisfying $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Suppose that $Z \subseteq |X|$ is a
closed subset such that $\Phi^Z_f$ is fully faithful. Then its essential image is a dense
triangulated subcategory of $D^b_{\operatorname{coh},Z}(X)$."

If `Φ^Z_f` is full, it is faithful by Lemma 2.13 (`faithful_quotientPush_of_full`). -/
theorem cor_image_essential_image
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) (h : IsStructureUnitIso f)
    {Z : Set (Pts X)} (hZ : IsClosed Z) [(quotientPush f hX hf hZ).Full] :
    (quotientPush f hX hf hZ).essImage.IsTriangulated ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage := by
  sorry

/-- **Corollary 3.12** (`cor:image`), the equivalence: let `f : Y ⟶ X` be a proper morphism to a
Noetherian algebraic space and `Z` a closed subset of `|X|` such that `Φ^Z_f` is full.  If the fibre
of `f` over every point of `Z` has index `1`, then `Φ^Z_f` is an equivalence.

Source statement: "If $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in Z$, then
$\Phi^Z_f$ is an equivalence."

The assumption `𝒪_X ≅ Rf_* 𝒪_Y` of the source is not needed, and a full `Φ^Z_f` is faithful by
Lemma 2.13. -/
theorem cor_image
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    {Z : Set (Pts X)} (hZ : IsClosed Z) [(quotientPush f hX hf hZ).Full]
    (hd : ∀ x ∈ Z, HasFibreIndexOne f x) : (quotientPush f hX hf hZ).IsEquivalence := by
  sorry

/-- **Corollary 3.12** (`cor:image`), the rational point: let `f : Y ⟶ X` be a proper morphism to a
Noetherian algebraic space and `x` a closed point of `X`, represented by a monomorphism
`r : Spec κ ⟶ X`, such that `Φ^{x}_f` is full.  If the fibre `Y ×_X Spec κ` has a `κ`-rational point
`s`, then `Φ^{x}_f` is an equivalence.

Source statement: "In particular, if $X = \operatorname{Spec}(S)$ for a Noetherian local ring $S$,
$Z = \{x\}$ for the closed point $x$ of $X$, and $Y \times_X \operatorname{Spec}(\kappa(x))$ has a
$\kappa(x)$-rational point, then $\Phi^Z_f$ is an equivalence."

Two printed hypotheses are not needed: that `X` is the spectrum of a local ring, and that
`𝒪_X ≅ Rf_* 𝒪_Y`. -/
theorem cor_image_rational_point {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : IsClosedPt x) [(quotientPush f hX hf hx).Full]
    {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom] {s : r.space ⟶ pullback f r.hom}
    (hs : s ≫ pullback.snd f r.hom = 𝟙 _) : (quotientPush f hX hf hx).IsEquivalence := by
  sorry

end DenseImage

/-- **Lemma 3.14 (1)** (`lem:triangulated-tor-regular-bounded`): let `a : V ⟶ W` be a morphism of
Noetherian algebraic spaces of finite Tor dimension.  Then `La^*` maps `D^b_{coh,T}(W)` into
`D^b_{coh,|a|⁻¹(T)}(V)`: an object `E` of the former is obtained from the objects `H^q(E)[-q]` by
finitely many cones, so `La^*E` is bounded below.

Source statement: "Suppose that $a$ has finite Tor dimension. Then $\mathbf{L}a^\ast$ maps
$D^b_{\operatorname{coh},T}(W)$ into $D^b_{\operatorname{coh},|a|^{-1}(T)}(V)$ for every closed
subset $T \subseteq |W|$."  The morphism need not be proper, nor `T` closed. -/
theorem lem_triangulated_tor_regular_bounded {V W : AlgebraicSpaces B S hS} {a : V ⟶ W}
    (h : RelativelyPerfect.HasGlobalFiniteTorDimension a)
    (hV : IsNoetherianSpace V) (hW : IsNoetherianSpace W) (T : Set (Pts W)) :
    DbCohSupported W T ≤ (DbCohSupported V (ptsMap a ⁻¹' T)).inverseImage (pull a) := by
  sorry

/-- **Lemma 3.14 (2)** (`lem:triangulated-tor-regular-regular`), the bound: let `a : V ⟶ W` be a
morphism of algebraic spaces with `W` regular of dimension at most `e`.  Then `ℋ^q(La^*F) = 0` for
every quasi-coherent module `F` on `W` and every `q < -e`.

Source statement: "Let $a\colon V \to W$ be a proper morphism of Noetherian algebraic spaces. [...]
Suppose that $W$ is regular of finite dimension $e$ [Tag 04N6]. Then $a$ has finite Tor dimension,
and one can take $n = e$."

Neither that `a` is proper nor that `V` and `W` are Noetherian is needed; a regular algebraic space
is locally Noetherian. -/
theorem lem_triangulated_tor_regular_regular_bound {V W : AlgebraicSpaces B S hS} (a : V ⟶ W)
    (hW : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) {F : Space.Modules.{u, u} B S hS W.1 W.2}
    (hF : qcoh W F) {q : ℤ} (hq : q < -e) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) q).obj
      ((pull a).obj ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS W.1 W.2) 0).obj F))) := by
  sorry

/-- **Lemma 3.14 (2)** (`lem:triangulated-tor-regular-regular`): a morphism `a : V ⟶ W` to a
regular algebraic space of finite dimension has finite Tor dimension.

Source statement: "Let $a\colon V \to W$ be a proper morphism of Noetherian algebraic spaces. [...]
Suppose that $W$ is regular of finite dimension $e$ [Tag 04N6]. Then $a$ has finite Tor dimension,
and one can take $n = e$."

The value `n = e` is `isZero_homology_pull_of_isRegularSpace`. -/
theorem lem_triangulated_tor_regular_regular {V W : AlgebraicSpaces B S hS} (a : V ⟶ W)
    (hW : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) : RelativelyPerfect.HasGlobalFiniteTorDimension a := by
  sorry

section Composition

attribute [local instance] pointTopology

variable {V W : AlgebraicSpaces B S hS}

/-- **Lemma 3.15** (`lem:composition-tor`): let `a : V ⟶ W` and `b : W ⟶ X` be proper morphisms of
Noetherian algebraic spaces such that `a` satisfies `𝒪_W ≅ Ra_*𝒪_V`, and let `T ⊆ |X|` be a closed
subset such that `La^*` maps `D^b_{coh,|b|⁻¹(T)}(W)` into `D^b_coh(V)`.  Then `Ra_*` induces an
exact equivalence of the quotients, whose composite with `Φ^T_b` is isomorphic to `Φ^T_{b ∘ a}`.

Source statement: "Then $\mathbf{R}a_\ast$ induces an exact equivalence
$D^b_{\operatorname{coh},|b \circ a|^{-1}(T)}(V)/\ker(\mathbf{R}(b \circ a)_\ast) \to
D^b_{\operatorname{coh},|b|^{-1}(T)}(W)/\ker(\mathbf{R}b_\ast)$. Its composite with $\Phi^T_b$ is
isomorphic to $\Phi^T_{b \circ a}$."

The functor is that induced by `Ra_*`: it is determined up to isomorphism by the compatibility with
the quotient functors, by the universal property of the Verdier quotient. -/
theorem lem_composition_tor {a : V ⟶ W} {b : W ⟶ X} (hX : IsNoetherianSpace X)
    (hW : IsNoetherianSpace W) (ha : IsProperHom a) (hb : IsProperHom b)
    (h : IsStructureUnitIso a) {T : Set (Pts X)} (hT : IsClosed T)
    (H : DbCohSupported W (ptsMap b ⁻¹' T) ≤ (DbCoh V).inverseImage (pull a)) :
    ∃ (Ψ : SupportedQuotient (a ≫ b) T ⥤ SupportedQuotient b T) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧ Ψ.IsEquivalence ∧
      Nonempty (toSupportedQuotient (a ≫ b) T ⋙ Ψ ≅
        supportedPushComp a b hW ha (hT.preimage (continuous_pointsMap B S hS b.hom)) ⋙
          toSupportedQuotient b T) ∧
      Nonempty (Ψ ⋙ quotientPush b hX hb hT ≅
        quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT) := by
  sorry

/-- **Lemma 3.15** (`lem:composition-tor`), the last claim: `Φ^T_{b ∘ a}` is fully faithful, or an
equivalence, if and only if `Φ^T_b` is.

Source statement: "Hence, $\Phi^T_{b \circ a}$ is fully faithful (resp.\ an equivalence) if, and
only if, $\Phi^T_b$ is such." -/
theorem lem_composition_tor_full_faithfulness {a : V ⟶ W} {b : W ⟶ X}
    (hW : IsNoetherianSpace W) (ha : IsProperHom a) (h : IsStructureUnitIso a) {T : Set (Pts X)}
    (H : DbCohSupported W (ptsMap b ⁻¹' T) ≤ (DbCoh V).inverseImage (pull a))
    (hX : IsNoetherianSpace X) (hb : IsProperHom b)
    (hT' : IsClosed T) :
    let Φ := quotientPush b hX hb hT'
    let Φ' := quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT'
    ((Φ'.Full ∧ Φ'.Faithful) ↔ Φ.Full ∧ Φ.Faithful) ∧ (Φ'.IsEquivalence ↔ Φ.IsEquivalence) := by
  sorry

/-- **Lemma 3.16 (1)** (`lem:composition-full-functor`): for proper morphisms `a : V ⟶ W` and
`b : W ⟶ X` of Noetherian algebraic spaces and a closed subset `T ⊆ |X|`, the functor `Ra_*` induces
an exact functor `Ψ` on the quotients, with `Φ^T_b ∘ Ψ ≅ Φ^T_{b ∘ a}`.  The
functor is determined up to isomorphism by the compatibility with the quotient functors, by the
universal property of the Verdier quotient.

Source statement: "The functor $\mathbf{R}a_\ast$ induces an exact functor
$\Psi\colon D^b_{\operatorname{coh},|b \circ a|^{-1}(T)}(V)/\ker(\mathbf{R}(b \circ a)_\ast) \to
D^b_{\operatorname{coh},|b|^{-1}(T)}(W)/\ker(\mathbf{R}b_\ast)$. Moreover,
$\Phi^T_b \circ \Psi \cong \Phi^T_{b \circ a}$."  The hypothesis on the unit
`𝒪_W ⟶ Ra_*𝒪_V` is not used. -/
theorem lem_composition_full_functor {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T) (hW : IsNoetherianSpace W) :
    ∃ (Ψ : SupportedQuotient (a ≫ b) T ⥤ SupportedQuotient b T) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧
      Nonempty (toSupportedQuotient (a ≫ b) T ⋙ Ψ ≅
        supportedPushComp a b hW ha (hT.preimage (continuous_pointsMap B S hS b.hom)) ⋙
          toSupportedQuotient b T) ∧
      Nonempty (Ψ ⋙ quotientPush b hX hb hT ≅
        quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT) := by
  sorry

/-- **Lemma 3.16 (2)** (`lem:composition-full-full`): let `a : V ⟶ W` and `b : W ⟶ X` be proper
morphisms of Noetherian algebraic spaces such that the unit `𝒪_W ⟶ Ra_*𝒪_V` has a left inverse, and
let `T ⊆ |X|` be a closed subset.  If `Φ^T_{b ∘ a}` is full, then `Φ^T_b` is fully faithful.

Source statement: "Let $a\colon V \to W$ and $b\colon W \to X$ be proper morphisms of Noetherian
algebraic spaces. Suppose that the unit $\mathcal{O}_W \to \mathbf{R}a_\ast\mathcal{O}_V$ has a left
inverse in $D(W)$ [...]. Consider a closed subset $T \subseteq |X|$. [...] If
$\Phi^T_{b \circ a}$ is full, then $\Phi^T_b$ is fully faithful." -/
theorem lem_composition_full_full {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : IsSplitMono (structureUnit a))
    [(quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).Full] :
    (quotientPush b hX hb hT).Full ∧ (quotientPush b hX hb hT).Faithful := by
  sorry

/-- **Lemma 3.16 (3)** (`lem:composition-full-image`): the essential image of `Φ^T_b` contains the
essential image of `Φ^T_{b ∘ a}`.

Source statement: "The essential image of $\Phi^T_b$ contains the essential image of
$\Phi^T_{b \circ a}$."  The hypothesis on the unit `𝒪_W ⟶ Ra_*𝒪_V` is not used. -/
theorem lem_composition_full_image {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T) :
    (quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).essImage ≤
      (quotientPush b hX hb hT).essImage := by
  sorry

/-- **Lemma 3.16** (`lem:composition-full`), the last claim for equivalences: if the unit
`𝒪_W ⟶ Ra_*𝒪_V` has a left inverse and `Φ^T_{b ∘ a}` is an equivalence, then so is `Φ^T_b`.

Source statement: "In particular, if $\Phi^T_{b \circ a}$ is an equivalence (resp.\ fully faithful
with dense image), then so is $\Phi^T_b$." -/
theorem lem_composition_full_equivalence {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : IsSplitMono (structureUnit a))
    [(quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).IsEquivalence] :
    (quotientPush b hX hb hT).IsEquivalence := by
  sorry

/-- **Lemma 3.16** (`lem:composition-full`), the last claim for dense images: if `Φ^T_{b ∘ a}` has
dense image, then so has `Φ^T_b`.  With (2), if the unit
`𝒪_W ⟶ Ra_*𝒪_V` has a left inverse and `Φ^T_{b ∘ a}` is fully faithful with dense image, then so is
`Φ^T_b`.

Source statement: "In particular, if $\Phi^T_{b \circ a}$ is an equivalence (resp.\ fully faithful
with dense image), then so is $\Phi^T_b$." -/
theorem lem_composition_full_dense_image {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : (quotientPush (a ≫ b) hX
      (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).HasRetractDenseImage) :
    (quotientPush b hX hb hT).HasRetractDenseImage := by
  sorry

end Composition

section Pointwise

attribute [local instance] pointTopology

/-- **Remark 4.2** (`rem:pointwise-setup`), (1), the criterion: a morphism of
`D^b_{coh,|f|⁻¹(T)}(Y)` is zero in the Verdier quotient by the kernel of `Rf_*` if and only if it
factors through an object of the kernel.  It is Lemma 2.1 (1)
(`CategoryTheory.ObjectProperty.map_eq_zero_iff_exists_fac`) for this kernel.

Source statement: "A morphism of $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ is zero in
$\mathcal{Q}_T$ if, and only if, it factors through an object of $\mathcal{K}_T$ [...]." -/
theorem rem_pointwise_setup_quotients_morphisms (f : Y ⟶ X) {T : Set (Pts X)}
    {A A' : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (φ : A ⟶ A') :
    (toSupportedQuotient f T).map φ = 0 ↔
      ∃ (K : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory) (_ : supportedKernel f T K)
        (a : A ⟶ K) (b : K ⟶ A'), a ≫ b = φ := by
  sorry

/-- **Remark 4.2** (`rem:pointwise-setup`), (1), the functor: for closed subsets `T' ⊆ T` of `|X|`,
the inclusion induces an exact functor from the Verdier quotient of `D^b_{coh,|f|⁻¹(T')}(Y)` by the
kernel of `Rf_*` to that of `D^b_{coh,|f|⁻¹(T)}(Y)`.  Its composite with `Φ^T_f` is `Φ^{T'}_f`
followed by the inclusion of `D^b_{coh,T'}(X)` into `D^b_{coh,T}(X)`.

Source statement: "Let $T^\prime \subseteq T \subseteq |X|$ be closed subsets. [...] Since
$\mathcal{K}_{T^\prime} \subseteq \mathcal{K}_T$, the inclusion induces an exact functor
$\mathcal{Q}_{T^\prime} \to \mathcal{Q}_T$ [...]. Its composite with $\Phi^T_f$ is
$\Phi^{T^\prime}_f$ followed by the inclusion of $D^b_{\operatorname{coh},T^\prime}(X)$ into
$D^b_{\operatorname{coh},T}(X)$."

The functor is determined up to isomorphism by the compatibility with the quotient functors, by the
universal property of the Verdier quotient. -/
theorem rem_pointwise_setup_quotients (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {T' T : Set (Pts X)} (hT' : IsClosed T') (hT : IsClosed T) (h : T' ⊆ T) :
    ∃ (Ψ : SupportedQuotient f T' ⥤ SupportedQuotient f T) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧
      Nonempty (toSupportedQuotient f T' ⋙ Ψ ≅
        supportedInclusion (Set.preimage_mono h) ⋙ toSupportedQuotient f T) ∧
      Nonempty (Ψ ⋙ quotientPush f hX hf hT ≅ quotientPush f hX hf hT' ⋙ supportedInclusion h) := by
  sorry

/-- **Remark 4.2** (`rem:pointwise-setup`), (2), morphisms: for a flat morphism `g : X' ⟶ X` and a
proper morphism `f : Y ⟶ X`, the functor `Lq^*` of the projection `q : Y ×_X X' ⟶ Y` sends a
morphism `α` of `D_qc(Y)` with `Rf_*α = 0` to a morphism with direct image zero under the
projection to `X'`.

Source statement: "By [the isomorphism above], [$\mathbf{L}(q^\prime)^\ast$] maps objects and
morphisms killed by $\mathbf{R}f_\ast$ to objects and morphisms killed by
$\mathbf{R}(p^\prime)_\ast$."  The claim on objects is `supportedKernel_le_inverseImage`. -/
theorem rem_pointwise_setup_base_change_morphisms {X' : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    {g : X' ⟶ X} (hf : IsProperHom f) (hg : IsFlatHom g) {E E' : D B S hS Y}
    (hE : Dqc Y E) {α : E ⟶ E'} (hα : (push f).map α = 0) :
    (push (pullback.snd f g)).map ((pull (pullback.fst f g)).map α) = 0 := by
  sorry

/-- **Remark 4.2** (`rem:pointwise-setup`), (2), the natural isomorphism and the objects: let
`f : Y ⟶ X` be proper and `g : X' ⟶ X` flat, for Noetherian algebraic spaces, with projections
`p : Y ×_X X' ⟶ X'` and `q : Y ×_X X' ⟶ Y`, and let `T ⊆ |X|` be closed.  Then `p` is proper, `q` is
flat, and the two preimages of `T` in `|Y ×_X X'|` agree.  There is an isomorphism
`Lg^* Rf_* M ≅ Rp_* Lq^* M`, natural in `M` in `D^b_{coh,|f|⁻¹(T)}(Y)`, where `Lq^*` takes values in
`D^b_{coh,|p|⁻¹(|g|⁻¹(T))}(Y ×_X X')`, and `Lq^*` sends the objects killed by `Rf_*` to objects
killed by `Rp_*`.

Source statement: "Since $f \circ q^\prime = g \circ p^\prime$, the preimages of $T$ in
$|Y \times_X X^\prime|$ under these two morphisms agree. As $q^\prime$ is flat,
$\mathbf{L}(q^\prime)^\ast$ maps $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ into
$D^b_{\operatorname{coh},|p^\prime|^{-1}(|g|^{-1}(T))}(Y \times_X X^\prime)$ [...]."

The isomorphism for all `M` in `D_qc(Y)`, and that `p` satisfies the condition of [Lan26m,
Definition 2.7], are Lemma 2.11 (1). -/
theorem rem_pointwise_setup_base_change {X' : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    {g : X' ⟶ X} (hX : IsNoetherianSpace X) (hX' : IsNoetherianSpace X') (hf : IsProperHom f)
    (hg : IsFlatHom g) {T : Set (Pts X)} (hT : IsClosed T) :
    ∃ (hp : IsProperHom (pullback.snd f g)) (hq : IsFlatHom (pullback.fst f g))
      (hs : ptsMap (pullback.fst f g) ⁻¹' (ptsMap f ⁻¹' T) =
        ptsMap (pullback.snd f g) ⁻¹' (ptsMap g ⁻¹' T)),
      Nonempty (supportedPush f hX hf hT ⋙ supportedPull g hg subset_rfl ≅
        supportedPull (pullback.fst f g) hq hs.subset ⋙ supportedPush (pullback.snd f g) hX' hp
          (hT.preimage (continuous_pointsMap B S hS g.hom))) ∧
      supportedKernel f T ≤ (supportedKernel (pullback.snd f g) (ptsMap g ⁻¹' T)).inverseImage
        (supportedPull (pullback.fst f g) hq hs.subset) := by
  sorry

/-- **Reminder 4.3** (`remind:pointwise-etale-noetherian`): an open subspace of a Noetherian
algebraic space is Noetherian.

Source statement: "Let $X$ be a Noetherian algebraic space. Note that every quasi-compact
quasi-separated algebraic space \'{e}tale over $X$ is Noetherian. Moreover, every open subspace of
$X$ is such a space."  The first sentence is Lemma 2.4 (5),
`isNoetherianSpace_of_isEtale_of_isQuasiCompactSpace`. -/
theorem remind_pointwise_etale_noetherian {U : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) :
    IsNoetherianSpace U := by
  sorry

variable {W V : AlgebraicSpaces B S hS} {j : V ⟶ W} {U : Subfunctor W.1}

/-- **Reminder 4.4** (`remind:pointwise-ed-square`), (1): for an elementary distinguished square
`(U ⊆ W, j : V ⟶ W)`, every point of `W` lies in `|U|` or in the image of `|j|`.  The two morphisms
are étale (AxiomMath's `isEtale_edsOpenHom` and `isEtale_edsEtaleHom`).  It is AxiomMath's
`mem_range_edsOpenHom_or_mem_range_edsEtaleHom`.

Source statement: "Let $(U \subseteq W, j\colon V \to W)$ be an elementary distinguished square.
Since $|T|$ lies in the image of $|j|$, the morphisms $U \to W$ and $V \to W$ form an \'{e}tale
covering." -/
theorem remind_pointwise_ed_square_covering
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom) (x : Pts W) :
    x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) ∨ x ∈ Set.range (ptsMap j) := by
  sorry

/-- **Reminder 4.4** (`remind:pointwise-ed-square`), (2): for an elementary distinguished square
`(U ⊆ W, j : V ⟶ W)` and a morphism `h : W' ⟶ W`, the preimage of `U` in `W'` and the projection
`W' ×_W V ⟶ W'` form an elementary distinguished square (Stacks, Tag 08GN, AxiomMath's
`isElementaryDistinguishedSquare_preimage`).  Its closed complement is
`edsComplementPoints_preimage`.

Source statement: "Let $(U \subseteq W, j\colon V \to W)$ be an elementary distinguished square and
$h\colon W^\prime \to W$ a morphism of algebraic spaces. By [Tag 08GN], the open subspace of
$W^\prime$ with underlying set $|h|^{-1}(|U|)$ and the projection $V \times_W W^\prime \to W^\prime$
form an elementary distinguished square." -/
theorem remind_pointwise_ed_square_base_change
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)
    {W' : AlgebraicSpaces B S hS} (h : W' ⟶ W) :
    IsElementaryDistinguishedSquare B S hS W'.2 (U.preimage h.hom) (pullback.fst h j).hom := by
  sorry

/-- **Reminder 4.4** (`remind:pointwise-ed-square`), (2), the closed complement: the points of `W'`
outside the preimage of `U` under `h : W' ⟶ W` are the preimage of `|W| ∖ |U|`.

Source statement: "Its closed complement is $|h|^{-1}(|W| \setminus |U|)$." -/
theorem remind_pointwise_ed_square_base_change_complement {W' : AlgebraicSpaces B S hS} (h : W' ⟶ W)
    (U : Subfunctor W.1) :
    edsComplementPoints B S hS (U.preimage h.hom) = ptsMap h ⁻¹' edsComplementPoints B S hS U := by
  sorry

/-- **Reminder 4.4** (`remind:pointwise-ed-square`), (3): an open subspace `U` of `W` and an open
immersion `j : V ⟶ W` with `|U| ∪ |V| = |W|` form an elementary distinguished square (AxiomMath's
`isElementaryDistinguishedSquare_of_compl_subset`).

Source statement: "Let $V$ be an open subspace of $W$ with $|U| \cup |V| = |W|$. Then $U$ and the
inclusion $V \to W$ form an elementary distinguished square because $V \times_W T \to T$ is a
surjective open immersion." -/
theorem remind_pointwise_ed_square_open (hU : IsOpenSubspace B S hS U)
    (hj : IsOpenImmersion B S hS j.hom)
    (h : Set.range (pointsMap B S hS U.toFunctor U.ι) ∪ Set.range (ptsMap j) = Set.univ) :
    IsElementaryDistinguishedSquare B S hS W.2 U j.hom := by
  sorry

/-- **Lemma 4.5** (`lem:phantom-criterion`), the last claim: let `f : Y ⟶ X` be a proper morphism
of Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y`, and `T ⊆ |X|` closed.  Every morphism of
`D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*` is the composite of two such morphisms.

Source statement: "Moreover, every morphism of $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ killed by
$\mathbf{R}f_\ast$ is the composite of two morphisms of
$D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ killed by $\mathbf{R}f_\ast$." -/
theorem lem_phantom_criterion_composites {f : Y ⟶ X} {T : Set (Pts X)}
    (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (hT : IsClosed T)
    {E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : E ⟶ F)
    (hα : (push f).map α.hom = 0) :
    ∃ (K : _) (a : E ⟶ K) (b : K ⟶ F),
      a ≫ b = α ∧ (push f).map a.hom = 0 ∧ (push f).map b.hom = 0 := by
  sorry

/-- **Lemma 4.5** (`lem:phantom-criterion`), the criterion: let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y`, and `T ⊆ |X|` closed.  The functor `Φ^T_f` is
fully faithful if and only if every morphism of `D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*` factors
through an object of `D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*`.

Source statement: "In [Setup 4.1], let $T \subseteq |X|$ be closed. Then $\Phi^T_f$ is fully
faithful if, and only if, every morphism of $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ killed by
$\mathbf{R}f_\ast$ factors through an object of
$\ker(\mathbf{R}f_\ast) \cap D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$." -/
theorem lem_phantom_criterion {f : Y ⟶ X} {T : Set (Pts X)}
    (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (hT : IsClosed T) :
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful ↔
      ∀ (E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory) (α : E ⟶ F),
        (push f).map α.hom = 0 →
          ∃ (K : _) (_ : supportedKernel f T K) (a : E ⟶ K) (b : K ⟶ F), a ≫ b = α := by
  sorry

/-- **Lemma 4.6** (`lem:regular-base`): let `S` be a regular local ring and `p : Z ⟶ Spec S` a
proper morphism from an algebraic space with `𝒪_{Spec S} ≅ Rp_*𝒪_Z`.  Then `Φ^T_p` is an
equivalence for every closed subset `T` of `Spec S`.

Source statement: "Let $S$ be a regular Noetherian local ring. Suppose
$p\colon Z \to \operatorname{Spec}(S)$ is a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(S)} \cong \mathbf{R}p_\ast\mathcal{O}_Z$. Then $\Phi^T_p$ is an
equivalence for every closed subset $T \subseteq \operatorname{Spec}(S)$."

The spectrum of `S` is an affine scheme `U` of the site whose ring of sections is `S`. -/
theorem lem_regular_base {V : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsRegularLocalRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
    {p : V ⟶ Affine.space U} (hU : IsNoetherianSpace (Affine.space U)) (hp : IsProperHom p)
    (h : IsStructureUnitIso p) {T : Set (Pts (Affine.space U))} (hT : IsClosed T) :
    (quotientPush p hU hp hT).IsEquivalence := by
  sorry

/-- **Lemma 4.7** (`lem:excision`), (1), the first bijection: for an elementary distinguished square
`(U ⊆ W, j : V ⟶ W)` and `E` in `D(W)` supported in `|W| ∖ |U|`, the restriction to `V` is bijective
on the morphisms from `E`.  It rests on the counit `j_!(E|_V) ⟶ E` (Stacks, Tag 08GG, AxiomMath's
`isIso_counit_derivedRestrict_of_cohomologySupportedOn`).

Source statement: "Let $W$ be a Noetherian algebraic space. Suppose $(U \subseteq W, j\colon V \to
W)$ is an elementary distinguished square with $V$ quasi-compact quasi-separated. Set $T := |W|
\setminus |U|$. [...] Let $E, A \in D(W)$ with $E$ supported in $T$. Then the restriction to $V$
gives bijections $\operatorname{Hom}_{D(W)}(E, A) \to \operatorname{Hom}_{D(V)}(E|_V, A|_V)$ [...]."
The finiteness conditions on `W` and `V` are not needed. -/
theorem lem_excision_hom_source
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom) {E : D B S hS W}
    (hE : supp W E ⊆ edsComplementPoints B S hS U) (A : D B S hS W) :
    Function.Bijective fun φ : E ⟶ A ↦ (pull j).map φ := by
  sorry

/-- **Lemma 4.7** (`lem:excision`), (1), the second bijection: for an elementary distinguished
square `(U ⊆ W, j : V ⟶ W)` and `E` in `D(W)` supported in `|W| ∖ |U|`, the restriction to `V` is
bijective on the morphisms to `E`.

Source statement: "Let $E, A \in D(W)$ with $E$ supported in $T$. Then the restriction to $V$ gives
bijections [...] $\operatorname{Hom}_{D(W)}(A, E) \to \operatorname{Hom}_{D(V)}(A|_V, E|_V)$."  The
finiteness conditions on `W` and `V` are not needed. -/
theorem lem_excision_hom_target
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom) {E : D B S hS W}
    (hE : supp W E ⊆ edsComplementPoints B S hS U) (A : D B S hS W) :
    Function.Bijective fun φ : A ⟶ E ↦ (pull j).map φ := by
  sorry

/-- **Lemma 4.7** (`lem:excision`), (2): for an elementary distinguished square `(U ⊆ W, j : V ⟶ W)`
of Noetherian algebraic spaces and a closed subset `Z` of `|W| ∖ |U|`, the restriction to `V` is an
equivalence from `D^b_{coh,Z}(W)` to `D^b_{coh,|j|⁻¹(Z)}(V)` with quasi-inverse `Rj_*`.

Source statement: "Let $Z \subseteq T$ be a closed subset. Then the restriction to $V$ is an
equivalence $D^b_{\operatorname{coh},Z}(W) \to D^b_{\operatorname{coh},|j|^{-1}(Z)}(V)$ with
quasi-inverse $\mathbf{R}j_\ast$."

A quasi-compact quasi-separated algebraic space étale over a Noetherian one is Noetherian (Lemma 2.4
(5)), so that the condition on `V` is the printed one. -/
theorem lem_excision_equivalence
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)
    (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V) {Z : Set (Pts W)} (hZ : IsClosed Z)
    (hZT : Z ⊆ edsComplementPoints B S hS U) :
    ∃ e : (DbCohSupported W Z).FullSubcategory ≌ (DbCohSupported V
    (ptsMap j ⁻¹' Z)).FullSubcategory,
      Nonempty (e.functor ≅ supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale) subset_rfl) ∧
      Nonempty (e.inverse ⋙ (DbCohSupported W Z).ι ≅
        (DbCohSupported V (ptsMap j ⁻¹' Z)).ι ⋙ push j) := by
  sorry

/-- **Lemma 4.7** (`lem:excision`), (3), the equivalences: let `(U ⊆ W, j : V ⟶ W)` be an elementary
distinguished square of Noetherian algebraic spaces, `f : Y ⟶ W` a proper morphism with projections
`p : Y ×_W V ⟶ V` and `q : Y ×_W V ⟶ Y`, and `Z` a closed subset of `|W| ∖ |U|`.  The restriction to
`Y ×_W V` is an equivalence from `D^b_{coh,|f|⁻¹(Z)}(Y)` to `D^b_{coh,|p|⁻¹(|j|⁻¹(Z))}(Y ×_W V)`,
under which the objects killed by `Rf_*` correspond to those killed by `Rp_*`.  It induces an
equivalence of the Verdier quotients, and the composite of this equivalence with the functor `Φ` of
`p` is isomorphic to `Φ^Z_f` followed by the restriction to `V`.

Source statement: "Moreover, the restriction to $Y \times_X V$ is an equivalence
$D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y) \to
D^b_{\operatorname{coh},|p|^{-1}(|j|^{-1}(Z))}(Y \times_X V)$. Under this equivalence, the objects
killed by $\mathbf{R}f_\ast$ correspond to the objects killed by $\mathbf{R}p_\ast$. The restriction
induces an equivalence $\mathcal{Q}_Z \to
D^b_{\operatorname{coh},|p|^{-1}(|j|^{-1}(Z))}(Y \times_X V)/\ker(\mathbf{R}p_\ast)$. The
isomorphism [...] for $g = j$ induces an isomorphism between the composite of this equivalence with
$\Phi^{|j|^{-1}(Z)}_p$ and the composite of $\Phi^Z_f$ with the restriction to $V$."

The functor on the quotients is determined up to isomorphism by the compatibility with the quotient
functors, by the universal property of the Verdier quotient.  That (1) and (2) hold for the
square on `Y`, with the closed complement `|f|⁻¹(|W| ∖ |U|)`, is Reminder 4.4 (2). -/
theorem lem_excision_source_equivalences
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)
    {f : Y ⟶ W} (hf : IsProperHom f) (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V)
    {Z : Set (Pts W)} (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) :
    ∃ (hp : IsProperHom (pullback.snd f j)) (hq : IsFlatHom (pullback.fst f j))
      (hs : ptsMap (pullback.fst f j) ⁻¹' (ptsMap f ⁻¹' Z) =
        ptsMap (pullback.snd f j) ⁻¹' (ptsMap j ⁻¹' Z)),
      (supportedPull (pullback.fst f j) hq hs.subset).IsEquivalence ∧
      supportedKernel f Z = (supportedKernel (pullback.snd f j) (ptsMap j ⁻¹' Z)).inverseImage
        (supportedPull (pullback.fst f j) hq hs.subset) ∧
      ∃ Ψ : SupportedQuotient f Z ⥤ SupportedQuotient (pullback.snd f j) (ptsMap j ⁻¹' Z),
        Ψ.IsEquivalence ∧
        Nonempty (toSupportedQuotient f Z ⋙ Ψ ≅ supportedPull (pullback.fst f j) hq hs.subset ⋙
          toSupportedQuotient (pullback.snd f j) (ptsMap j ⁻¹' Z)) ∧
        Nonempty (quotientPush f hW hf hZ ⋙
            supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale) subset_rfl ≅
          Ψ ⋙ quotientPush (pullback.snd f j) hV hp
            (hZ.preimage (continuous_pointsMap B S hS j.hom))) := by
  sorry

/-- **Lemma 4.7** (`lem:excision`), (3), the functors: in the situation of (3), the projection
`p : Y ×_W V ⟶ V` is proper, and `Φ^Z_f` is full, faithful, essentially surjective, or has dense
image, if and only if the functor `Φ` of `p` for `|j|⁻¹(Z)` has the same property.

Source statement: "In particular, $\Phi^Z_f$ is fully faithful (resp.\ an equivalence) if, and only
if, $\Phi^{|j|^{-1}(Z)}_p$ is such." -/
theorem lem_excision_source
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)
    {f : Y ⟶ W} (hf : IsProperHom f) (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V)
    {Z : Set (Pts W)} (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) :
    ∃ hp : IsProperHom (pullback.snd f j),
      let Φ := quotientPush f hW hf hZ
      let Φ' := quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))
      (Φ.Full ↔ Φ'.Full) ∧ (Φ.Faithful ↔ Φ'.Faithful) ∧ (Φ.EssSurj ↔ Φ'.EssSurj) ∧
        (Φ.HasRetractDenseImage ↔ Φ'.HasRetractDenseImage) := by
  sorry

/-- **Lemma 4.8** (`lem:spaces-base-quotient`): for an open immersion `i : V ⟶ W` to a Noetherian
algebraic space and a closed subset `Z` of `|W|`, the restriction to `V` induces an equivalence from
the Verdier quotient of `D^b_{coh,Z}(W)` by `D^b_{coh,Z ∩
    (|W| ∖ |V|)}(W)` to `D^b_{coh,|i|⁻¹(Z)}(V)`.

Source statement: "Let $W$ be a Noetherian algebraic space and $U \subseteq W$ an open subspace. Set
$T := |W| \setminus |U|$. Suppose that $Z \subseteq |W|$ is a closed subset. Then the restriction to
$U$ induces an equivalence $D^b_{\operatorname{coh},Z}(W)/D^b_{\operatorname{coh},Z \cap T}(W) \to
D^b_{\operatorname{coh},Z \cap |U|}(U)$."

The functor is determined up to isomorphism by its composite with the quotient functor, by the
universal property of the Verdier quotient. -/
theorem lem_spaces_base_quotient (hW : IsNoetherianSpace W) (i : V ⟶ W)
    (hi : IsOpenImmersion B S hS i.hom) {Z : Set (Pts W)} (hZ : IsClosed Z) :
    let K := (DbCohSupported W (Z ∩ (Set.range (ptsMap i))ᶜ)).inverseImage (DbCohSupported W Z).ι
    ∃ Ψ : K.trW.Localization ⥤ (DbCohSupported V (ptsMap i ⁻¹' Z)).FullSubcategory,
      Ψ.IsEquivalence ∧ Nonempty (K.trW.Q ⋙ Ψ ≅ supportedPull i
        (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hi)) subset_rfl) := by
  sorry

section SmallerSupport

variable {V : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
  {j : Affine.space V ⟶ X} {U : Subfunctor X.1} {f : Y ⟶ X} {T' Z : Set (Pts X)}

/-- **Remark 4.10** (`rem:pointwise-square`): let `(U ⊆ X, j : V ⟶ X)` be an elementary
distinguished square with `V = Spec A` affine, `f : Y ⟶ X` a proper morphism to a Noetherian
algebraic space with `𝒪_X ≅ Rf_*𝒪_Y`, and `p : Y ×_X V ⟶ V` the projection.  Then `A` is Noetherian,
`p` is a proper morphism to a Noetherian algebraic space with `𝒪_V ≅ Rp_*𝒪`, and Lemma 4.7 applies:
for every closed subset `T'` of `|X| ∖ |U|`, the restrictions to `V` and to `Y ×_X V` are
equivalences on the complexes supported over `T'` and on the Verdier quotients.

Source statement: "In [Setup 4.9], $A$ is Noetherian (see [Lemma 2.4 (5)]). Moreover, $p$ satisfies
[Setup 4.1] (see [Remark 4.2 (2)]) and [Lemma 4.7] applies." -/
theorem rem_pointwise_square
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) ∧
      (IsNoetherianSpace (Affine.space V) ∧ IsProperHom (pullback.snd f j) ∧
        IsStructureUnitIso (pullback.snd f j)) ∧
      ∀ {T' : Set (Pts X)}, IsClosed T' → T' ⊆ edsComplementPoints B S hS U →
        (supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale)
          (subset_refl (ptsMap j ⁻¹' T'))).IsEquivalence ∧
        ∃ (hq : IsFlatHom (pullback.fst f j))
          (hs : ptsMap (pullback.fst f j) ⁻¹' (ptsMap f ⁻¹' T') =
            ptsMap (pullback.snd f j) ⁻¹' (ptsMap j ⁻¹' T')),
          (supportedPull (pullback.fst f j) hq hs.subset).IsEquivalence ∧
          ∃ Ψ : SupportedQuotient f T' ⥤ SupportedQuotient (pullback.snd f j) (ptsMap j ⁻¹' T'),
            Ψ.IsEquivalence ∧
            Nonempty (toSupportedQuotient f T' ⋙ Ψ ≅
              supportedPull (pullback.fst f j) hq hs.subset ⋙
                toSupportedQuotient (pullback.snd f j) (ptsMap j ⁻¹' T')) := by
  sorry

/-- **Lemma 4.12** (`lem:cross`), (1): let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished
square with `V` affine, `f : Y ⟶ X` a proper morphism to a Noetherian algebraic space, and
`T' ⊆ |X| ∖ |U|` a closed subset.  Every morphism `A ⟶ K` of bounded coherent complexes on `Y` with
`A` supported over `T'` and `Rf_*K = 0` factors through a bounded coherent complex supported over
`T'` with direct image zero.

Source statement: "In [Setup 4.9], let $Z \subseteq |X|$ be closed. [...] Let
$B \in D^b_{\operatorname{coh},|f|^{-1}(Z \cap T)}(Y)$. Suppose that
$\kappa \in D^b_{\operatorname{coh}}(Y)$ satisfies $\mathbf{R}f_\ast\kappa = 0$. Then every morphism
$B \to \kappa$ factors through an object of $\mathcal{K}_{Z \cap T}$."  It is the case
`T' = Z ∩ (|X| ∖ |U|)`.  The isomorphism $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ of the
setup is not needed in this lemma. -/
theorem lem_cross_factor (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U) {A K : D B S hS Y}
    (hA : DbCohSupported Y (ptsMap f ⁻¹' T') A) (hK : DbCoh Y K) (hK' : IsZero ((push f).obj K))
    (φ : A ⟶ K) :
    ∃ (E : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) (_ : supportedKernel f T' E)
      (a : A ⟶ E.obj) (b : E.obj ⟶ K), a ≫ b = φ := by
  sorry

/-- **Lemma 4.12** (`lem:cross`), (2): in the situation of (1), let `Z` be a subset of `|X|` that
contains `T'`.  Every morphism `w : A ⟶ D` of the Verdier quotient of `D^b_{coh,|f|⁻¹(Z)}(Y)` by the
kernel of `Rf_*`, with `A` supported over `T'`, is represented by a roof `A ⟵ A' ⟶ D` whose first
leg is a morphism of `D^b_{coh,|f|⁻¹(T')}(Y)` with cone in the kernel of `Rf_*`.

Source statement: "Let $B \in D^b_{\operatorname{coh},|f|^{-1}(Z \cap T)}(Y)$ and
$D \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$. Then every morphism $B \to D$ of $\mathcal{Q}_Z$ is
represented by a roof $B \xleftarrow{\sigma} B^\prime \xrightarrow{v} D$ with
$B^\prime \in D^b_{\operatorname{coh},|f|^{-1}(Z \cap T)}(Y)$ and
$\operatorname{cone}(\sigma) \in \mathcal{K}_{Z \cap T}$." -/
theorem lem_cross_roof (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U)
    (h : T' ⊆ Z)
    (A : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory)
    (D : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (w : (toSupportedQuotient f Z).obj ((supportedInclusion (Set.preimage_mono h)).obj A) ⟶
      (toSupportedQuotient f Z).obj D) :
    ∃ (A' : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) (σ : A' ⟶ A)
      (v : (supportedInclusion (Set.preimage_mono h)).obj A' ⟶ D), (supportedKernel f T').trW σ ∧
        (toSupportedQuotient f Z).map ((supportedInclusion (Set.preimage_mono h)).map σ) ≫ w =
          (toSupportedQuotient f Z).map v := by
  sorry

/-- **Lemma 4.12** (`lem:cross`), (3): in the situation of (1), let `Z` be a subset of `|X|` that
contains `T'`.  The functor from the Verdier quotient of `D^b_{coh,|f|⁻¹(T')}(Y)` by the kernel of
`Rf_*` to that of `D^b_{coh,|f|⁻¹(Z)}(Y)` induced by the inclusion is fully faithful.

Source statement: "The functor $\mathcal{Q}_{Z \cap T} \to \mathcal{Q}_Z$ induced by the inclusion
is fully faithful."

The functor is determined up to isomorphism by the compatibility with the quotient functors, by the
universal property of the Verdier quotient. -/
theorem lem_cross_ff (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U) (h : T' ⊆ Z) :
    ∃ (Ψ : SupportedQuotient f T' ⥤ SupportedQuotient f Z) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧
      Nonempty (toSupportedQuotient f T' ⋙ Ψ ≅
        supportedInclusion (Set.preimage_mono h) ⋙ toSupportedQuotient f Z) ∧
      Ψ.Full ∧ Ψ.Faithful := by
  sorry

/-- **Lemma 4.12** (`lem:cross`), (4): in the situation of (1), let `Z` be a closed subset of `|X|`
that contains `T'`, and let `p : Y ×_X V ⟶ V` be the projection.  If the functor `Φ` of `p` for
`|j|⁻¹(Z)` is fully faithful, then so are the functor `Φ` of `p` for `|j|⁻¹(T')` and `Φ^{T'}_f`.

Source statement: "Suppose that $\Phi^{|j|^{-1}(Z)}_p$ is fully faithful. Then
$\Phi^{|j|^{-1}(Z \cap T)}_p$ and $\Phi^{Z \cap T}_f$ are fully faithful."

That `V` is Noetherian follows from `hX`; that `p` is proper does as well; the
hypotheses `hV` and `hp` only name it. -/
theorem lem_cross_restrict (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U)
    (hZ : IsClosed Z) (h : T' ⊆ Z) (hV : IsNoetherianSpace (Affine.space V))
    (hp : IsProperHom (pullback.snd f j))
    (H : (quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Faithful) :
    ((quotientPush (pullback.snd f j) hV hp
        (hT'.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV hp
        (hT'.preimage (continuous_pointsMap B S hS j.hom))).Faithful) ∧
      (quotientPush f hX hf hT').Full ∧ (quotientPush f hX hf hT').Faithful := by
  sorry

/-- **Lemma 4.12** (`lem:cross`), (5): in the situation of (1), let `Z` be a closed subset of `|X|`
that contains `T'`, and suppose that `Φ^{T'}_f` is fully faithful.  Let `A` and `D` be bounded
coherent complexes on `Y` supported over `Z`, one of them supported over `T'`.  Then `Φ^Z_f` is
bijective on the morphisms from `A` to `D`.

Source statement: "Suppose that $\Phi^{Z \cap T}_f$ is fully faithful. Let
$B, D \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$ be such that $B$ or $D$ is supported in
$|f|^{-1}(Z \cap T)$. Then the map
$\operatorname{Hom}_{\mathcal{Q}_Z}(B, D) \to \operatorname{Hom}_{D(X)}(\mathbf{R}f_\ast B,
\mathbf{R}f_\ast D)$ induced by $\Phi^Z_f$ is bijective."  Only the fullness of `Φ^{T'}_f` is
used. -/
theorem lem_cross_bij (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U)
    (hZ : IsClosed Z) (h : T' ⊆ Z)
    [(quotientPush f hX hf hT').Full]
    (A D : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (hAD : supp Y A.obj ⊆ ptsMap f ⁻¹' T' ∨ supp Y D.obj ⊆ ptsMap f ⁻¹' T') :
    Function.Bijective ((quotientPush f hX hf hZ).map :
      ((toSupportedQuotient f Z).obj A ⟶ (toSupportedQuotient f Z).obj D) → _) := by
  sorry

end SmallerSupport

/-- **Theorem 4.13** (`thm:affine-pointwise`): let `R` be a Noetherian ring, `X = Spec R`,
`f : Y ⟶ X` a proper morphism from an algebraic space with `𝒪_X ≅ Rf_*𝒪_Y`, and `T` a closed subset
of `X`.  If the functor `Φ^{𝔭}` of the projection `Y ×_X Spec R_𝔭 ⟶ Spec R_𝔭` is fully faithful for
every `𝔭 ∈ T`, then `Φ^T_f` is fully faithful.

Source statement: "Let $R$ be a Noetherian ring. Set $X := \operatorname{Spec}(R)$. Suppose
$f\colon Y \to X$ is a proper morphism from an algebraic space $Y$ satisfying
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Pick a closed subset $T \subseteq X$. For a
prime ideal $\mathfrak{p}$ of $R$, denote also by $\mathfrak{p}$ the closed point of
$\operatorname{Spec}(R_{\mathfrak{p}})$. Set $p^\prime\colon Y \times_X
\operatorname{Spec}(R_{\mathfrak{p}}) \to \operatorname{Spec}(R_{\mathfrak{p}})$ to be the
projection. Assume that $\Phi^{\{\mathfrak{p}\}}_{p^\prime}$ is fully faithful for every
$\mathfrak{p} \in T$. Then $\Phi^T_f$ is fully faithful."

The scheme `X` is an affine Noetherian scheme `U` of the site; `R_𝔭` is its local ring at `p`.

The premises that the spectrum of the local ring is Noetherian, that the projection is proper and
that the closed point is closed hold; they only name what the functor depends on. -/
theorem thm_affine_pointwise {U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    {f : Y ⟶ Affine.space U} (hX : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {T : Set (Pts (Affine.space U))} (hT : IsClosed T)
    (H : ∀ x : (BigFppfOver.toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm x ∈ T →
      ∀ (hx : IsNoetherianSpace (Affine.space (stalkObject U x)))
        (hp : IsProperHom (pullback.snd f (stalkHom U x)))
        (hc : IsClosed ({stalkClosedPoint x} : Set (Pts (Affine.space (stalkObject U x))))),
        (quotientPush (pullback.snd f (stalkHom U x)) hx hp hc).Full ∧
          (quotientPush (pullback.snd f (stalkHom U x)) hx hp hc).Faithful) :
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful := by
  sorry

/-- **Theorem 4.14** (`thm:ed-gluing`): let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished
square with `V` affine, `f : Y ⟶ X` a proper morphism of Noetherian algebraic spaces with
`𝒪_X ≅ Rf_*𝒪_Y`, and `Z` a closed subset of `|X|`.  If the functors `Φ` of the projections
`Y ×_X U ⟶ U` and `Y ×_X V ⟶ V`, for the preimages of `Z`, are fully faithful, then `Φ^Z_f` is fully
faithful.

Source statement: "In [Setup 4.9], let $Z \subseteq |X|$ be closed. Denote by
$p^\prime\colon Y \times_X U \to U$ the projection. Suppose that $\Phi^{Z \cap |U|}_{p^\prime}$ and
$\Phi^{|j|^{-1}(Z)}_p$ are fully faithful. Then $\Phi^Z_f$ is fully faithful."

For `Y ×_X U ⟶ U` only fullness is used.  That `U` and `V` are Noetherian and that the
projections are proper follows; the hypotheses `hU`, `hV`, `hp` and `hq` only name it. -/
theorem thm_ed_gluing {V : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {j : Affine.space V ⟶ X} {U : Subfunctor X.1}
    {f : Y ⟶ X} (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (h : IsStructureUnitIso f) {Z : Set (Pts X)}
    (hZ : IsClosed Z) (hU : IsNoetherianSpace (edsOpen B S hS hsq))
    (hV : IsNoetherianSpace (Affine.space V))
    (hq : IsProperHom (pullback.snd f (edsOpenHom B S hS hsq)))
    (hp : IsProperHom (pullback.snd f j))
    (HU : (quotientPush (pullback.snd f (edsOpenHom B S hS hsq)) hU hq
        (hZ.preimage (continuous_pointsMap B S hS (edsOpenHom B S hS hsq).hom))).Full)
    (HV : (quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Faithful) :
    (quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful := by
  sorry

/-- **Theorem 4.15** (`thm:spaces-induction`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` and `Z` a closed subset of `|X|`.  Suppose that for every
étale morphism `a : W ⟶ X` from an affine scheme the functor `Φ` of the projection `Y ×_X W ⟶ W` for
`|a|⁻¹(Z)` is fully faithful.  Then `Φ^Z_f` is fully faithful with dense image, and it is an
equivalence if the fibre of `f` over every point of `Z` has index `1`.

Source statement: "In [Setup 4.1], let $Z \subseteq |X|$ be closed. For an affine scheme $W$ with an
\'{e}tale morphism $a\colon W \to X$, denote by $p\colon Y \times_X W \to W$ the projection. Assume
that $\Phi^{|a|^{-1}(Z)}_p$ is fully faithful for every such $W$ and $a$. Then $\Phi^Z_f$ is fully
faithful with dense image. Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every
$x \in Z$, then $\Phi^Z_f$ is an equivalence."

The premises that `W` is Noetherian and that the projection is proper hold; they only name what the
functor depends on. -/
theorem thm_spaces_induction {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (H : ∀ (W : BigFppfOver B S hS) (a : Affine.space W ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) → IsEtale B S hS a.hom →
      ∀ (hW : IsNoetherianSpace (Affine.space W)) (hp : IsProperHom (pullback.snd f a)),
        (quotientPush (pullback.snd f a) hW hp
          (hZ.preimage (continuous_pointsMap B S hS a.hom))).Full ∧
        (quotientPush (pullback.snd f a) hW hp
          (hZ.preimage (continuous_pointsMap B S hS a.hom))).Faithful) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ x ∈ Z, HasFibreIndexOne f x) → (quotientPush f hX hf hZ).IsEquivalence) := by
  sorry

/-- **Theorem 4.16 (1)** (`thm:pointwise-etale`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` and `T` a closed subset of `|X|`.  Suppose that for every
étale morphism `a : W ⟶ X` from an affine scheme and every point `w` of `W` over `T` such that
`𝒪_{W,w}` is not regular, the functor `Φ^{w}` of the projection `Y ×_X Spec 𝒪_{W,w} ⟶ Spec 𝒪_{W,w}`
is fully faithful.  Then `Φ^T_f` is fully faithful with dense image, and it is an equivalence if the
fibre of `f` over every point of `T` has index `1`.

Source statement: "In [Setup 4.1], let $T \subseteq |X|$ be closed. Below, a point of a scheme also
denotes the closed point of the spectrum of its local ring. Assume that one of the following
conditions holds: (1) For every affine scheme $W$, every \'{e}tale morphism $a\colon W \to X$, and
every point $w \in W$ with $|a|(w) \in T$ such that $\mathcal{O}_{W,w}$ is not regular,
$\Phi^{\{w\}}_p$ is fully faithful. Here $p\colon Y \times_X \operatorname{Spec}(\mathcal{O}_{W,w})
\to \operatorname{Spec}(\mathcal{O}_{W,w})$ is the projection. [...] Then $\Phi^T_f$ is fully
faithful with dense image. Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every
$x \in T$, then $\Phi^T_f$ is an equivalence."

The premises that the spectrum of the local ring is Noetherian, that the projection is proper and
that the closed point is closed hold; they only name what the functor depends on. -/
theorem thm_pointwise_etale {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (H : ∀ (W : BigFppfOver B S hS) (a : Affine.space W ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) → IsEtale B S hS a.hom →
      ∀ w : (BigFppfOver.toScheme B S hS).obj W,
        ptsMap a ((pointsEquivScheme B S hS W).symm w) ∈ Z →
        ¬ IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj W).presheaf.stalk w) →
      ∀ (hw : IsNoetherianSpace (Affine.space (stalkObject W w)))
        (hp : IsProperHom (pullback.snd f (stalkHom W w ≫ a)))
        (hc : IsClosed ({stalkClosedPoint w} : Set (Pts (Affine.space (stalkObject W w))))),
        (quotientPush (pullback.snd f (stalkHom W w ≫ a)) hw hp hc).Full ∧
          (quotientPush (pullback.snd f (stalkHom W w ≫ a)) hw hp hc).Faithful) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ x ∈ Z, HasFibreIndexOne f x) → (quotientPush f hX hf hZ).IsEquivalence) := by
  sorry

/-- **Theorem 4.16 (2)** (`thm:pointwise-zariski`): let `X` be a Noetherian scheme, `f : Y ⟶ X` a
proper morphism from an algebraic space with `𝒪_X ≅ Rf_*𝒪_Y` and `T` a closed subset of `X`.
Suppose that for every `x ∈ T` such that `𝒪_{X,x}` is not regular, the functor `Φ^{x}` of the
projection `Y ×_X Spec 𝒪_{X,x} ⟶ Spec 𝒪_{X,x}` is fully faithful.  Then `Φ^T_f` is fully faithful
with dense image, and it is an equivalence if the fibre of `f` over every point of `T` has index
`1`.

Source statement: "In [Setup 4.1], let $T \subseteq |X|$ be closed. Below, a point of a scheme also
denotes the closed point of the spectrum of its local ring. Assume that one of the following
conditions holds: [...] (2) The algebraic space $X$ is a scheme. Moreover, for every $x \in T$ such
that $\mathcal{O}_{X,x}$ is not regular, $\Phi^{\{x\}}_p$ is fully faithful. Here
$p\colon Y \times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to
\operatorname{Spec}(\mathcal{O}_{X,x})$ is the projection. Then $\Phi^T_f$ is fully faithful with
dense image. Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in T$,
then $\Phi^T_f$ is an equivalence."

The scheme `X` is an object `U` of the site.

The premises that the spectrum of the local ring is Noetherian, that the projection is proper and
that the closed point is closed hold; they only name what the functor depends on. -/
theorem thm_pointwise_zariski {U : BigFppfOver B S hS}
    {f : Y ⟶ Affine.space U} (hX : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {T : Set (Pts (Affine.space U))} (hT : IsClosed T)
    (H : ∀ x : (BigFppfOver.toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm x ∈ T →
      ¬ IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk x) →
      ∀ (hx : IsNoetherianSpace (Affine.space (stalkObject U x)))
        (hp : IsProperHom (pullback.snd f (stalkHom U x)))
        (hc : IsClosed ({stalkClosedPoint x} : Set (Pts (Affine.space (stalkObject U x))))),
        (quotientPush (pullback.snd f (stalkHom U x)) hx hp hc).Full ∧
          (quotientPush (pullback.snd f (stalkHom U x)) hx hp hc).Faithful) :
    ((quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful ∧
      (quotientPush f hX hf hT).HasRetractDenseImage) ∧
      ((∀ x ∈ T, HasFibreIndexOne f x) → (quotientPush f hX hf hT).IsEquivalence) := by
  sorry

end Pointwise

end

/-! ### Section 5: completion and henselizations -/

section Completion

open IsLocalRing DCAG.CategoricalPreliminaries

variable {Y' : AlgebraicSpaces B S hS} {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {T T' : BigFppfOver B S hS} {e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R)}
  {e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of R')} {c : T' ⟶ T}
  {f : Y ⟶ yonedaSpace B S hS T} {x : Pts (yonedaSpace B S hS T)}
  {x' : Pts (yonedaSpace B S hS T')}

/-- **Lemma 5.1** (`lem:completion-unit-tensor`), the first assertion; `η_{𝒪_Y}` is
`structureUnit g` and `η_E` is the unit of the adjunction of `Lg^*` and `Rg_*`.

Source statement: "Let $g\colon Y^\prime \to Y$ be a quasi-compact quasi-separated morphism of
Noetherian algebraic spaces. Pick $E \in D_{\operatorname{qc}}(Y)$. Then there exists an isomorphism
$\sigma_E\colon \mathbf{R}g_\ast\mathcal{O}_{Y^\prime} \otimes^{\mathbf{L}} E \to
\mathbf{R}g_\ast\mathbf{L}g^\ast E$ such that the unit $\eta_E$ is the composite of
$E \cong \mathcal{O}_Y \otimes^{\mathbf{L}} E$, $\eta_{\mathcal{O}_Y} \otimes^{\mathbf{L}}
\operatorname{id}_E$, and $\sigma_E$." -/
theorem lem_completion_unit_tensor (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) {E : D B S hS Y} (hE : Dqc Y E) :
    ∃ σ : tensorObj ((push g).obj (structureObj Y')) E ≅ (push g).obj ((pull g).obj E),
      (pullPushAdj g).unit.app E = (tensorLeftUnitor Y).inv.app E ≫
        ((tensor Y).map (structureUnit g)).app E ≫ σ.hom := by
  sorry

/-- **Lemma 5.1** (`lem:completion-unit-tensor`), the second assertion.

Source statement: "In particular, if $K$ is a cone of $\eta_{\mathcal{O}_Y}$, then
$K \otimes^{\mathbf{L}} E$ is a cone of $\eta_E$." -/
theorem lem_completion_unit_tensor_cones (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) {K : D B S hS Y}
    {k : (push g).obj (structureObj Y') ⟶ K} {d : K ⟶ (structureObj Y)⟦(1 : ℤ)⟧}
    (hK : Triangle.mk (structureUnit g) k d ∈ distTriang _) {E : D B S hS Y} (hE : Dqc Y E) :
    ∃ (b : (push g).obj ((pull g).obj E) ⟶ tensorObj K E) (c : tensorObj K E ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((pullPushAdj g).unit.app E) b c ∈ distTriang _ := by
  sorry

/-- **Lemma 5.1** (`lem:completion-unit-tensor`), the last assertion.

Source statement: "Moreover, if $\eta_{\mathcal{O}_Y}$ has a left inverse, then so does
$\eta_E$." -/
theorem lem_completion_unit_tensor_left_inverses (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) (h : IsSplitMono (structureUnit g)) {E : D B S hS Y}
    (hE : Dqc Y E) : IsSplitMono ((pullPushAdj g).unit.app E) := by
  sorry

/-- **Lemma 5.2** (`lem:completion-flat-local`), (1), the first assertion.  The spectra of `R` and
`R'` are the objects `T` and `T'` of the site, by `e` and `e'`, and `x` and `x'` are their closed
points.

Source statement: "Let $(A,\mathfrak{m}) \to (A^\prime,\mathfrak{m}^\prime)$ be a flat homomorphism
of Noetherian local rings. Suppose that $\mathfrak{m}A^\prime = \mathfrak{m}^\prime$. Denote by
$c\colon \operatorname{Spec}(A^\prime) \to \operatorname{Spec}(A)$ the corresponding morphism.
Consider a proper morphism $f\colon Y \to \operatorname{Spec}(A)$ of Noetherian algebraic spaces.
Set $p$ [...] and $q$ [...] to be the projections. Define respectively $W \subseteq |Y|$ and
$W^\prime \subseteq |Y \times_{\operatorname{Spec}(A)} \operatorname{Spec}(A^\prime)|$ to be the
sets of points lying over the closed points of $\operatorname{Spec}(A)$ and of
$\operatorname{Spec}(A^\prime)$. Then [...] The morphism $p$ is a proper morphism of Noetherian
algebraic spaces and $W^\prime = |q|^{-1}(W)$." -/
theorem lem_completion_flat_local_proper [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) ∧
      IsNoetherianSpace (pullback f (representedSpaceMap B S hS c)) ∧
      ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'} =
        ptsMap (pullback.fst f (representedSpaceMap B S hS c)) ⁻¹' (ptsMap f ⁻¹' {x}) := by
  sorry

/-- **Lemma 5.2** (`lem:completion-flat-local`), (1), the second assertion.

Source statement: "If $f$ satisfies $\mathcal{O}_{\operatorname{Spec}(A)} \cong
\mathbf{R}f_\ast\mathcal{O}_Y$, then $p$ satisfies the same condition." -/
theorem lem_completion_flat_local_proper_unit [Module.Flat R R'] (h : IsStructureUnitIso f)
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) := by
  sorry

/-- **Lemma 5.2** (`lem:completion-flat-local`), (2), the first assertion.

Source statement: "The functor $\mathbf{L}q^\ast$ maps $D^b_{\operatorname{coh},W}(Y)$ into
$D^b_{\operatorname{coh},W^\prime}(Y \times_{\operatorname{Spec}(A)}
\operatorname{Spec}(A^\prime))$." -/
theorem lem_completion_flat_local_pullback_supports [IsLocalRing R] [IsLocalRing R']
    [IsNoetherianRing R] [IsNoetherianRing R'] [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    DbCohSupported Y (ptsMap f ⁻¹' {x}) ≤
      (DbCohSupported (pullback f (representedSpaceMap B S hS c))
        (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'})).inverseImage
          (pull (pullback.fst f (representedSpaceMap B S hS c))) := by
  sorry

/-- **Lemma 5.2** (`lem:completion-flat-local`), (2), the second assertion: the isomorphism is
that of the base change morphisms.

Source statement: "Moreover, there exists an isomorphism $\mathbf{L}c^\ast\mathbf{R}f_\ast E \cong
\mathbf{R}p_\ast\mathbf{L}q^\ast E$, natural in $E \in D_{\operatorname{qc}}(Y)$." -/
theorem lem_completion_flat_local_pullback [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    ∃ φ : (Dqc Y).ι ⋙ push f ⋙ pull (representedSpaceMap B S hS c) ≅
        (Dqc Y).ι ⋙ pull (pullback.fst f (representedSpaceMap B S hS c)) ⋙
          push (pullback.snd f (representedSpaceMap B S hS c)),
      ∀ E, φ.hom.app E = smallEtaleDerivedModuleBaseChangeMap B S hS f
        (representedSpaceMap B S hS c) _ _ pullback.condition E.obj := by
  sorry

/-- **Lemma 5.2** (`lem:completion-flat-local`), (2), the last assertion.

Source statement: "In particular, $\mathbf{L}q^\ast$ maps objects and morphisms of
$D_{\operatorname{qc}}(Y)$ killed by $\mathbf{R}f_\ast$ to objects and morphisms killed by
$\mathbf{R}p_\ast$." -/
theorem lem_completion_flat_local_pullback_kernel [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    (∀ E : D B S hS Y, Dqc Y E → IsZero ((push f).obj E) →
      IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj
        ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj E))) ∧
    ∀ (E F : D B S hS Y) (α : E ⟶ F), Dqc Y E → Dqc Y F → (push f).map α = 0 →
      (push (pullback.snd f (representedSpaceMap B S hS c))).map
        ((pull (pullback.fst f (representedSpaceMap B S hS c))).map α) = 0 := by
  sorry

/-- **Lemma 5.2** (`lem:completion-flat-local`), (3), for every `C` in `D_qc(Y)`.

Source statement: "Pick $C \in D^b_{\operatorname{coh}}(Y)$. Suppose that $\mathbf{L}q^\ast C$ is
supported in $W^\prime$ and that $\mathbf{R}p_\ast\mathbf{L}q^\ast C = 0$. Then $C$ is supported in
$W$ and $\mathbf{R}f_\ast C = 0$." -/
theorem lem_completion_flat_local_descent [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R']
    [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') {C : D B S hS Y} (hC : Dqc Y C)
    (hs : supp _ ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj C) ⊆
      ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'})
    (h : IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj
      ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj C))) :
    supp Y C ⊆ ptsMap f ⁻¹' {x} ∧ IsZero ((push f).obj C) := by
  sorry

/-- **Reminder 5.3** (`remind:completion-completion`): the completion is a Noetherian local ring,
flat over the ring, with maximal ideal generated by that of the ring and the same residue field.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring. Denote by $\widehat{R}$ its
$\mathfrak{m}$-adic completion. [...] $\widehat{R}$ is a Noetherian ring, $R \to \widehat{R}$ is
flat, and $\widehat{R}/\mathfrak{m}\widehat{R} = k$. [...] Hence, $\widehat{R}$ is local with
maximal ideal $\mathfrak{m}\widehat{R}$." -/
theorem remind_completion_completion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    IsNoetherianRing (AdicCompletion (maximalIdeal R) R) ∧
      Module.Flat R (AdicCompletion (maximalIdeal R) R) ∧
      (maximalIdeal R).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) =
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ∧
      Function.Bijective (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) := by
  sorry

/-- **Proposition 5.4** (`prop:completion`), (1).

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring. Denote by $x$ and
$\widehat{x}$ the closed points of $\operatorname{Spec}(R)$ and $\operatorname{Spec}(\widehat{R})$.
Set $c\colon \operatorname{Spec}(\widehat{R}) \to \operatorname{Spec}(R)$ to be the canonical
morphism. Consider a proper morphism $f\colon Y \to \operatorname{Spec}(R)$ of Noetherian algebraic
spaces. Denote by $p$ [...] and $q$ [...] the projections. Define respectively $W \subseteq |Y|$ and
$\widehat{W}$ [...] to be the sets of points lying over $x$ and over $\widehat{x}$. Then [...] The
functors $\mathbf{L}q^\ast$ and $\mathbf{L}c^\ast$ restrict to equivalences
$D^b_{\operatorname{coh},W}(Y) \to D^b_{\operatorname{coh},\widehat{W}}(Y
\times_{\operatorname{Spec}(R)} \operatorname{Spec}(\widehat{R}))$, $D^b_{\operatorname{coh},\{x\}}
(\operatorname{Spec}(R)) \to D^b_{\operatorname{coh},\{\widehat{x}\}}
(\operatorname{Spec}(\widehat{R}))$.
Moreover, $\mathbf{L}c^\ast \circ \mathbf{R}f_\ast \cong \mathbf{R}p_\ast \circ
\mathbf{L}q^\ast$ on $D^b_{\operatorname{coh},W}(Y)$." -/
theorem prop_completion_equivalence [IsLocalRing R] [IsNoetherianRing R]
    {eR : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal R) R))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion (maximalIdeal R) R))))
    (hf : IsProperHom f) (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsEquivalenceOn (DbCohSupported Y (ptsMap f ⁻¹' {x}))
        (DbCohSupported (pullback f (representedSpaceMap B S hS c))
          (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'}))
        (pull (pullback.fst f (representedSpaceMap B S hS c))) ∧
      IsEquivalenceOn (DbCohSupported (yonedaSpace B S hS T) {x})
        (DbCohSupported (yonedaSpace B S hS T') {x'})
        (pull (representedSpaceMap B S hS c)) ∧
      Nonempty ((DbCohSupported Y (ptsMap f ⁻¹' {x})).ι ⋙ push f ⋙
          pull (representedSpaceMap B S hS c) ≅
        (DbCohSupported Y (ptsMap f ⁻¹' {x})).ι ⋙
          pull (pullback.fst f (representedSpaceMap B S hS c)) ⋙
            push (pullback.snd f (representedSpaceMap B S hS c))) := by
  sorry

/-- **Proposition 5.4** (`prop:completion`), (2).  That `Spec R` and `Spec R̂` are Noetherian and
`p` is proper is Lemma 5.2 (1).

Source statement: "Suppose that $f$ satisfies $\mathcal{O}_{\operatorname{Spec}(R)} \cong
\mathbf{R}f_\ast\mathcal{O}_Y$. Then so does $p$. Moreover, $\Phi^{\{x\}}_f$ is fully faithful if,
and only if, $\Phi^{\{\widehat{x}\}}_p$ is fully faithful." -/
theorem prop_completion_ff [IsLocalRing R] [IsNoetherianRing R]
    {eR : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal R) R))}
    (h : IsStructureUnitIso f)
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion (maximalIdeal R) R))))
    (hf : IsProperHom f) (hT : IsNoetherianSpace (yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) ∧
      ((quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful ↔
        (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) := by
  sorry

/-- **Lemma 5.5** (`lem:completion-henselian`).  The space `Y` is Noetherian because it is proper
over the spectrum.

Source statement: "Let $(S,\mathfrak{n},k)$ be a henselian Noetherian local ring with closed point
$s$ and $S^{\textrm{sh}}$ be a strict Henselization of $S$ with closed point $s^{\textrm{sh}}$.
Suppose $f\colon Y \to \operatorname{Spec}(S)$ is a proper morphism of Noetherian algebraic spaces
satisfying $\mathcal{O}_{\operatorname{Spec}(S)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Denote by $p$
[...] the projection. If $\Phi^{\{s^{\textrm{sh}}\}}_p$ is fully faithful, then $\Phi^{\{s\}}_f$ is
fully faithful." -/
theorem lem_completion_henselian {A H : Type u} [CommRing A] [HenselianLocalRing A]
    [IsNoetherianRing A] [CommRing H] [IsLocalRing H] [Algebra A H]
    (K : Type u) [Field K] [Algebra (ResidueField A) K] [IsSepClosure (ResidueField A) K]
    [IsHenselization A K H] {e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of A)}
    {e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of H)}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A H)))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (hΦ : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful := by
  sorry

/-- **Theorem 5.6 (1)** (`thm:residue-proper`).  The ring `A` is a strict henselization of the
completion of `R`, and `T'` is the spectrum of its completion.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring with closed point $x$.
Suppose $f\colon Y \to \operatorname{Spec}(R)$ is a proper morphism of Noetherian algebraic spaces
satisfying $\mathcal{O}_{\operatorname{Spec}(R)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Define $k^s$
to be a separable closure of $k$. Denote by $R^{\prime\prime} :=
\widehat{(\widehat{R})^{\textrm{sh}}}$ the completion of the strict Henselization of $\widehat{R}$
with respect to $k \subseteq k^s$. Set $x^{\prime\prime}$ to be its closed point and $p\colon Y
\times_{\operatorname{Spec}(R)} \operatorname{Spec}(R^{\prime\prime}) \to
\operatorname{Spec}(R^{\prime\prime})$ to be the projection. Then the following hold: (1) The
morphism $p$ is a proper morphism of Noetherian algebraic spaces satisfying the condition of
[Definition 2.7]. If $Y$ is regular, then so is $Y \times_{\operatorname{Spec}(R)}
\operatorname{Spec}(R^{\prime\prime})$." -/
theorem thm_residue_proper [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    {eA : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal A) A))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eA.hom ≫ Spec.map (CommRingCat.ofHom
        ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
          ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
            (algebraMap R (AdicCompletion (maximalIdeal R) R))))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) :
    IsNoetherianSpace (yonedaSpace B S hS T') ∧
      IsNoetherianSpace (pullback f (representedSpaceMap B S hS c)) ∧
      IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) ∧
      IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) ∧
      (IsRegularSpace Y → IsRegularSpace (pullback f (representedSpaceMap B S hS c))) := by
  sorry

/-- **Theorem 5.6 (2)** (`thm:residue-ff`).

Source statement: [in the setting quoted at (1)] "If $\Phi^{\{x^{\prime\prime}\}}_p$ is fully
faithful, then so is $\Phi^{\{x\}}_f$." -/
theorem thm_residue_ff [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    {eA : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal A) A))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eA.hom ≫ Spec.map (CommRingCat.ofHom
        ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
          ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
            (algebraMap R (AdicCompletion (maximalIdeal R) R))))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (hΦ : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful := by
  sorry

/-- **Remark 5.8** (`rem:ff-supported-isomorphism`), property (FF).

Source statement: "Let $A$ be a Noetherian local ring. Properties $(\textrm{FF})$ and
$(\textrm{EQ})$ depend only on the isomorphism class of $A$." -/
theorem rem_ff_supported_isomorphism_ff {A A' : Type u} [CommRing A] [CommRing A']
    (E : A ≃+* A') (h : HasFullyFaithfulDirectImages B S hS A) :
    HasFullyFaithfulDirectImages B S hS A' := by
  sorry

/-- **Remark 5.8** (`rem:ff-supported-isomorphism`), property (EQ).

Source statement: "Let $A$ be a Noetherian local ring. Properties $(\textrm{FF})$ and
$(\textrm{EQ})$ depend only on the isomorphism class of $A$." -/
theorem rem_ff_supported_isomorphism_eq {A A' : Type u} [CommRing A] [CommRing A']
    (E : A ≃+* A') (h : HasEquivalenceDirectImages B S hS A) :
    HasEquivalenceDirectImages B S hS A' := by
  sorry

/-- **Proposition 5.9 (1)** (`prop:local-reduction-regular`).

Source statement: "Let $A$ be a Noetherian local ring. Then [...] if $A$ is regular, then $A$ has
property $(\textrm{EQ})$." -/
theorem prop_local_reduction_regular (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    HasEquivalenceDirectImages B S hS A := by
  sorry

/-- **Proposition 5.9 (2)** (`prop:local-reduction-complete`).

Source statement: "Let $A$ be a Noetherian local ring. Then [...] if
$\widehat{(\widehat{A})^{\textrm{sh}}}$ has property $(\textrm{FF})$, then so does $A$." -/
theorem prop_local_reduction_complete [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    (h : HasFullyFaithfulDirectImages B S hS (AdicCompletion (maximalIdeal A) A)) :
    HasFullyFaithfulDirectImages B S hS R := by
  sorry

end Completion

/-! ### Section 6: ascent along a closed subspace -/

section Ascent

open AlgebraicGeometry.BigFppfOver

variable {V W : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)]

/-- **Lemma 6.3** (`lem:ascent-global`).  The affine scheme $\operatorname{Spec}(A)$ is an affine
object `U` of the site with $A = \Gamma(U, \mathcal{O}_U)$, the ring map
$A \to \Gamma(W, \mathcal{O}_W)$ is `globalFunctionsOfMap q`, and $H^i(W, \mathcal{O}_W)$ is
$\operatorname{Hom}(\mathcal{O}_W, \mathcal{O}_W[i])$.

Source statement: "Let $A$ be a Noetherian ring and $q\colon W \to \operatorname{Spec}(A)$ be a
proper morphism of algebraic spaces. Then $q$ satisfies $\mathcal{O}_{\operatorname{Spec}(A)} \cong
\mathbf{R}q_\ast\mathcal{O}_W$ if, and only if, the ring map $A \to \Gamma(W,\mathcal{O}_W)$ is
bijective and $H^i(W,\mathcal{O}_W) = 0$ for all $i > 0$."

It is not needed that $A$ is Noetherian. -/
theorem lem_ascent_global (q : W ⟶ Affine.space U) (hq : IsProperHom q) :
    IsStructureUnitIso q ↔ Function.Bijective (globalFunctionsOfMap q) ∧
      ∀ i : ℤ, 0 < i → Subsingleton (structureObj W ⟶ (structureObj W)⟦i⟧) := by
  sorry

/-- **Lemma 6.4** (`lem:ascent-factor`), (1).  The closed immersion $\iota$ is `specQuotientHom J`.

Source statement: "Let $A$ be a ring, $J \subseteq A$ be an ideal, and $q\colon W \to
\operatorname{Spec}(A)$ be a morphism of algebraic spaces. Denote by $\iota\colon
\operatorname{Spec}(A/J) \to \operatorname{Spec}(A)$ the closed immersion. Then [...] Suppose that
$J\mathcal{O}_W = 0$, i.e. the ring map $A \to \Gamma(W,\mathcal{O}_W)$ maps $J$ to zero. Then there
exists a unique morphism $q^\prime\colon W \to \operatorname{Spec}(A/J)$ with
$\iota \circ q^\prime = q$ (we call it the morphism induced by $q$). If $q$ is proper, then so is
$q^\prime$. Moreover, $|q^\prime|^{-1}(T) = |q|^{-1}(|\iota|(T))$ for every subset $T$ of
$\operatorname{Spec}(A/J)$." -/
theorem lem_ascent_factor_exists (q : W ⟶ Affine.space U) (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hJ : J ≤ RingHom.ker (globalFunctionsOfMap q)) :
    (∃! q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J), q' ≫ specQuotientHom J = q) ∧
      ∀ q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J), q' ≫ specQuotientHom J = q →
        (IsProperHom q → IsProperHom q') ∧
          ∀ T : Set (Pts (Affine.space (specQuotientOverSite B S hS U J))),
            ptsMap q' ⁻¹' T = ptsMap q ⁻¹' (ptsMap (specQuotientHom J) '' T) := by
  sorry

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- **Lemma 6.4** (`lem:ascent-factor`), (1), the two forms of the hypothesis.  The ideal
$J\mathcal{O}_W$ is `baseIdealSheaf q J`, the submodule of $\mathcal{O}_W$ generated by the local
sections $as$ with $a \in J$ and $s$ a local section of $\mathcal{O}_W$.

Source statement: "Suppose that $J\mathcal{O}_W = 0$, i.e. the ring map
$A \to \Gamma(W,\mathcal{O}_W)$ maps $J$ to zero." -/
theorem lem_ascent_factor_exists_hypothesis (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    baseIdealSheaf q J = ⊥ ↔ J ≤ RingHom.ker (globalFunctionsOfMap q) := by
  sorry

/-- **Lemma 6.4** (`lem:ascent-factor`), (2): the projection
$W \times_{\operatorname{Spec}(A)} \operatorname{Spec}(A/J) \to W$ is a closed immersion with ideal
$J\mathcal{O}_W$, and its image on points is $|q|^{-1}(V(J))$.

Source statement: "The closed subspace $W \times_{\operatorname{Spec}(A)} \operatorname{Spec}(A/J)$
of $W$ is the closed subspace defined by the ideal $J\mathcal{O}_W$. Its underlying set is
$|q|^{-1}(V(J))$." -/
theorem lem_ascent_factor_fibre (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    IsClosedImmersion B S hS (pullback.fst q (specQuotientHom J)).hom ∧
      kernelIdealSheaf B S hS (pullback.fst q (specQuotientHom J)) = baseIdealSheaf q J ∧
      Set.range (ptsMap (pullback.fst q (specQuotientHom J))) =
        ptsMap q ⁻¹' Affine.zeroLocusPoints U J := by
  sorry

/-- **Lemma 6.5** (`lem:ascent-criterion`), with its conditions (1)–(3)
(`lem:ascent-criterion-factor`, `lem:ascent-criterion-iso`, `lem:ascent-criterion-zero`), which are
the last three conjuncts of the hypothesis `H`.  The functor $\mathbf{L}p^\ast$ on $D(S)$ is
`pullAffine p`.

Source statement: "Let $S$ be a Noetherian ring and $p\colon Z \to \operatorname{Spec}(S)$ be a
proper morphism of algebraic spaces satisfying $\mathcal{O}_{\operatorname{Spec}(S)} \cong
\mathbf{R}p_\ast\mathcal{O}_Z$. Suppose that, for every $N \in D^b_{\operatorname{coh}}(S)$ and
every integer $m$, there exist an integer $n \geq m$, an $S$-module $M$, a bounded complex $A$ of
finitely generated free $S$-modules, a distinguished triangle
$M[n] \xrightarrow{c} A \xrightarrow{a} N \xrightarrow{b} M[n+1]$ in $D(S)$, an object
$G \in D^b_{\operatorname{coh}}(Z)$, and morphisms $t\colon \mathbf{L}p^\ast M[n] \to G$ and
$c_Z\colon G \to \mathbf{L}p^\ast A$ in $D(Z)$ with the following properties: (1) the composite
$c_Z \circ t$ equals $\mathbf{L}p^\ast(c)$; (2) the morphism $\mathbf{R}p_\ast(t)$ is an
isomorphism; (3) the composite $\tau \circ \mathbf{L}p^\ast(a) \circ c_Z$ is zero, where
$\tau\colon \mathbf{L}p^\ast N \to \tau_{\geq -n}\mathbf{L}p^\ast N$ is the truncation. Then
$\Phi_p$ is an equivalence." -/
theorem lem_ascent_criterion (hU : IsNoetherianSpace (Affine.space U)) (p : W ⟶ Affine.space U)
    (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (H : ∀ N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)),
      DerivedCategoryB.derivedCategoryBBounded
        (fun M : ModuleCat.{u} _ ↦ Module.Finite Γ((toScheme B S hS).obj U, ⊤) M) N →
      ∀ m : ℤ, ∃ n : ℤ, m ≤ n ∧
        ∃ (M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))
          (A : CochainComplex (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ℤ),
          (∃ a b : ℤ, A.IsStrictlyGE a ∧ A.IsStrictlyLE b) ∧
          (∀ i, Module.Finite Γ((toScheme B S hS).obj U, ⊤) (A.X i) ∧
            Module.Free Γ((toScheme B S hS).obj U, ⊤) (A.X i)) ∧
          ∃ (c : ((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧ ⟶ DerivedCategory.Q.obj A)
            (a : DerivedCategory.Q.obj A ⟶ N)
            (b : N ⟶ (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧)⟦(1 : ℤ)⟧),
            Triangle.mk c a b ∈ distTriang _ ∧
            ∃ (G : D B S hS W) (_ : DbCoh W G)
              (t : (pullAffine p).obj (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧) ⟶ G)
              (cZ : G ⟶ (pullAffine p).obj (DerivedCategory.Q.obj A)),
              t ≫ cZ = (pullAffine p).map c ∧
              IsIso ((push p).map t) ∧
              cZ ≫ (pullAffine p).map a ≫
                (DerivedCategory.TStructure.t.truncGEπ (-n)).app ((pullAffine p).obj N) = 0) :
    (quotientPushTop p hU hp).IsEquivalence := by
  sorry

/-- **Lemma 6.5** (`lem:ascent-criterion`), the case of a field.

Source statement: "In particular, if $S$ is a field, then $\Phi_p$ is an equivalence." -/
theorem lem_ascent_criterion_field (hU : IsNoetherianSpace (Affine.space U))
    (p : W ⟶ Affine.space U) (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (hk : IsField Γ((toScheme B S hS).obj U, ⊤)) :
    (quotientPushTop p hU hp).IsEquivalence := by
  sorry

/-- **Theorem 6.6** (`thm:ascent`).  The ideal of a closed immersion is `kernelIdealSheaf`, and
`idealSmul` is the product of ideals.  The condition $J\mathcal{O}_V = 0$ is the existence of the
induced morphism `p'`, by Lemma 6.4 (1).  That $\operatorname{Spec}(S/J)$ is Noetherian is an
argument of the functor $\Phi_{p^\prime}$.

Source statement: "Let $(S,\mathfrak{n})$ be a Noetherian local ring and $p\colon Z \to
\operatorname{Spec}(S)$ be a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(S)} \cong \mathbf{R}p_\ast\mathcal{O}_Z$. Consider an ideal
$J \subseteq S$ and a closed immersion $j\colon V \to Z$ of algebraic spaces with ideal
$\mathcal{I} \subseteq \mathcal{O}_Z$. Suppose that
$\mathcal{I} \cdot \mathfrak{n}\mathcal{O}_Z = 0$ and $J\mathcal{O}_V = 0$. Denote by
$p^\prime\colon V \to \operatorname{Spec}(S/J)$ the morphism induced by $p \circ j$ (see [Lemma 6.4
(1)]). Then $p^\prime$ is proper. Moreover, if $\Phi_{p^\prime}$ is an equivalence, then so is
$\Phi_p$." -/
theorem thm_ascent [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (p : W ⟶ Affine.space U) (hp : IsProperHom p)
    (h : IsStructureUnitIso p) (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) (j : V ⟶ W)
    (hj : IsClosedImmersion B S hS j.hom)
    (hI : DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS W))
      (kernelIdealSheaf B S hS j)
      (baseIdealSheaf p (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) = ⊥)
    (p' : V ⟶ Affine.space (specQuotientOverSite B S hS U J))
    (hp' : p' ≫ specQuotientHom J = j ≫ p) :
    IsProperHom p' ∧ ∀ (hU' : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
      (hp'' : IsProperHom p'),
      (quotientPushTop p' hU' hp'').IsEquivalence → (quotientPushTop p hU hp).IsEquivalence := by
  sorry

/-- **Lemma 6.8** (`lem:unit-forced`).  The closed point $\mathfrak{a}$ is `x`, and only fullness is
assumed of the functors, which implies the printed statement.

Source statement: "Let $(A,\mathfrak{a},\kappa)$ be a Noetherian local ring and $q\colon W \to
\operatorname{Spec}(A)$ be a proper morphism of algebraic spaces with $W$ nonempty. Denote also by
$\mathfrak{a}$ the closed point of $\operatorname{Spec}(A)$. If $\Phi_q$ or
$\Phi^{\{\mathfrak{a}\}}_q$ is fully faithful, then $q$ satisfies
$\mathcal{O}_{\operatorname{Spec}(A)} \cong \mathbf{R}q_\ast\mathcal{O}_W$." -/
theorem lem_unit_forced [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (q : W ⟶ Affine.space U) (hq : IsProperHom q)
    [Nonempty (Pts W)] {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    (h : (quotientPushTop q hU hq).Full ∨ (quotientPush q hU hq hx).Full) :
    IsStructureUnitIso q := by
  sorry

end Ascent

/-! ### Section 7: chains of ideals -/

section Towers

open AlgebraicGeometry.BigFppfOver

attribute [local instance] ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass

variable {V : AlgebraicSpaces B S hS}

/-- **Lemma 7.1** (`lem:towers-representatives`), (1).  The ideal $\mathcal{I}$ is given by the
closed subspace `Z` which it defines, whose set of points is the support of
$\mathcal{O}_V/\mathcal{I}$.  The canonical functor is the one induced by the inclusion of
$\operatorname{Coh}_W(V)$ into the $\mathcal{O}_V$-modules; it is unique up to isomorphism.

Source statement: "Let $V$ be a Noetherian algebraic space, $\mathcal{I} \subseteq \mathcal{O}_V$
an ideal, and $W \subseteq |V|$ the support of $\mathcal{O}_V/\mathcal{I}$. Denote by
$\operatorname{Coh}_W(V)$ the category of coherent $\mathcal{O}_V$-modules with support in $W$.
[...] The canonical functor $D^b(\operatorname{Coh}_W(V)) \to D^b_{\operatorname{coh},W}(V)$ is an
equivalence." -/
theorem lem_towers_representatives_equivalence (hV : IsNoetherianSpace V)
    (Z : ClosedSubspaces B S hS V.1) :
    ∃ Φ : DerivedCategory.Bounded
          (cohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))).FullSubcategory ⥤
        (DbCohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))).FullSubcategory,
      Nonempty (Φ ⋙ ObjectProperty.ι _ ≅ DerivedCategory.Bounded.ι ⋙
        (cohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))).ι.mapDerivedCategory ⋙
          (isCoherent.{u, u} B S hS V.1 V.2).ι.mapDerivedCategory) ∧ Φ.IsEquivalence := by
  sorry

/-- **Lemma 7.1** (`lem:towers-representatives`), (2).  The closed subspace `Z` is defined by
$\mathcal{I}$, and its `n`-th infinitesimal neighbourhood by $\mathcal{I}^{n+1}$, so that `n ≥ 0`
is the printed $c = n + 1 \geq 1$.

Source statement: "For $c \geq 1$, consider the closed immersion $i_c\colon V_c \to V$ defined by
$\mathcal{I}^c$. [...] Let $\varphi$ be a morphism of $D^b_{\operatorname{coh},W}(V)$. Then
$\varphi$ is isomorphic to $\mathbf{R}(i_c)_\ast(\varphi_c)$ for some $c \geq 1$ and morphism
$\varphi_c$ of $D^b_{\operatorname{coh}}(V_c)$." -/
theorem lem_towers_representatives_morphisms (hV : IsNoetherianSpace V)
    (Z : ClosedSubspaces B S hS V.1) {E E' : D B S hS V}
    (hE : DbCohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) E)
    (hE' : DbCohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) E') (φ : E ⟶ E') :
    ∃ (n : ℕ) (C C' : D B S hS (closedSubspaceSpace B S hS V (nthOrderNeighbourhood B S hS V Z n)))
      (φn : C ⟶ C'), DbCoh _ C ∧ DbCoh _ C' ∧
        Nonempty (Arrow.mk ((push (nthOrderNeighbourhoodInclusion B S hS V Z n)).map φn) ≅
          Arrow.mk φ) := by
  sorry

/-- **Lemma 7.1** (`lem:towers-representatives`), (3).  The closed immersion $i_{cc^\prime}$ is `i`,
which is determined by its composite with the inclusion of the larger neighbourhood.

Source statement: "Given $c \leq c^\prime$, define $i_{cc^\prime}\colon V_c \to V_{c^\prime}$ to be
the closed immersion with $i_{c^\prime} \circ i_{cc^\prime} = i_c$. [...] Let $c \geq 1$ be an
integer and $\varphi_c$ a morphism of $D^b_{\operatorname{coh}}(V_c)$ with
$\mathbf{R}(i_c)_\ast(\varphi_c) = 0$. Then there exists $c^\prime \geq c$ with
$\mathbf{R}(i_{cc^\prime})_\ast(\varphi_c) = 0$." -/
theorem lem_towers_representatives_zero (hV : IsNoetherianSpace V)
    (Z : ClosedSubspaces B S hS V.1) (n : ℕ)
    {C C' : D B S hS (closedSubspaceSpace B S hS V (nthOrderNeighbourhood B S hS V Z n))}
    (hC : DbCoh _ C) (hC' : DbCoh _ C') (φ : C ⟶ C')
    (hφ : (push (nthOrderNeighbourhoodInclusion B S hS V Z n)).map φ = 0) :
    ∃ (m : ℕ) (_ : n ≤ m)
      (i : closedSubspaceSpace B S hS V (nthOrderNeighbourhood B S hS V Z n) ⟶
        closedSubspaceSpace B S hS V (nthOrderNeighbourhood B S hS V Z m)),
      i ≫ nthOrderNeighbourhoodInclusion B S hS V Z m =
        nthOrderNeighbourhoodInclusion B S hS V Z n ∧ (push i).map φ = 0 := by
  sorry

variable {Y : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]

/-- **Proposition 7.2** (`prop:cofinal`), with its assumptions (i) and (ii) (`prop:cofinal-i`,
`prop:cofinal-ii`).  Faithfulness is assumed for one pair $(Z,J)$ for each `b` only, so that the
printed statement follows.  The morphism $p_{Z,J}$ is `p`; it exists if and only if
$J\mathcal{O}_Z = 0$, by Lemma 6.4 (1).

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring with closed point $x$.
Suppose $f\colon Y \to \operatorname{Spec}(R)$ is a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(R)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Define $\Lambda$ to be a
set of pairs $(Z,J)$, where $Z \subseteq Y$ is a closed subspace and $J \subsetneq R$ is an ideal
with $J\mathcal{O}_Z = 0$ [...]. For $(Z,J) \in \Lambda$, denote by $\mathcal{I}_Z \subseteq
\mathcal{O}_Y$ the ideal of $Z$ and by $i_Z\colon Z \to Y$ the closed immersion. Given such a pair,
let $p_{Z,J}\colon Z \to \operatorname{Spec}(R/J)$ be the morphism induced by $f \circ i_Z$ [...].
Denote also by $x$ the closed point of $\operatorname{Spec}(R/J)$. Assume the following: (i) for
every $b \geq 1$, there exists $(Z,J) \in \Lambda$ with $\mathcal{I}_Z \subseteq
\mathfrak{m}^b\mathcal{O}_Y$ and $J \subseteq \mathfrak{m}^b$; (ii) for every $(Z,J) \in \Lambda$,
$\Phi^{\{x\}}_{p_{Z,J}}$ is faithful. Then $\Phi^{\{x\}}_f$ is fully faithful." -/
theorem prop_cofinal (f : Y ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    (hΛ : ∀ b : ℕ, 1 ≤ b → ∃ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ Y)
      (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
      (p : Z ⟶ Affine.space (specQuotientOverSite B S hS U J))
      (hJ : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
      (hp : IsProperHom p) (x' : Pts (Affine.space (specQuotientOverSite B S hS U J)))
      (hx' : IsClosedPt x'),
      IsClosedImmersion B S hS i.hom ∧ p ≫ specQuotientHom J = i ≫ f ∧
        kernelIdealSheaf B S hS i ≤
          baseIdealSheaf f (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ b) ∧
        J ≤ IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ b ∧
        (quotientPush p hJ hp hx').Faithful) :
    (quotientPush f hU hf hx).Full ∧ (quotientPush f hU hf hx).Faithful := by
  sorry

/-- **Theorem 7.4** (`thm:tower`).  A chain with the conditions (a), (b) and (c) of Definition
7.3 is `IsAcyclicChain f I`.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring with closed point $x$.
Suppose $f\colon Y \to \operatorname{Spec}(R)$ is a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(R)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Assume that there
exists a chain of ideals of $\mathcal{O}_Y$ satisfying [Definition 7.3 (a), (b), and (c)]. Then
$\Phi^{\{x\}}_f$ is an equivalence." -/
theorem thm_tower (f : Y ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    {I : ℕ → (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule}
    (hI : IsAcyclicChain f I) : (quotientPush f hU hf hx).IsEquivalence := by
  sorry

end Towers

/-! ### Appendix A: fibres of index one -/

section IndexTests

open AlgebraicGeometry.BigFppfOver

variable {V W X Y : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}

/-- **Lemma A.9** (`lem:appendix-generation-nilpotent`).  The filtration `Fil` is indexed by all
natural numbers and is zero from the index `n` on.

Source statement: "Let $V$ be a Noetherian algebraic space and $\iota\colon W \to V$ be a closed
immersion with ideal $\mathcal{I}$. Suppose that $\mathcal{F}$ is a coherent
$\mathcal{O}_V$-module supported in $|\iota|(|W|)$. Then $\mathcal{I}^n\mathcal{F} = 0$ for some
$n \geq 1$. Moreover, $\mathcal{F}$ has a filtration $\mathcal{F} = \mathcal{F}_0 \supseteq
\mathcal{F}_1 \supseteq \cdots \supseteq \mathcal{F}_n = 0$ by coherent submodules such that
$\mathcal{F}_j/\mathcal{F}_{j+1} \cong \iota_\ast\mathcal{G}_j$ for coherent
$\mathcal{O}_W$-modules $\mathcal{G}_j$." -/
theorem lem_appendix_generation_nilpotent (hV : IsNoetherianSpace V) (ι : W ⟶ V)
    (hι : IsClosedImmersion B S hS ι.hom) {F : Space.Modules.{u, u} B S hS V.1 V.2}
    (hF : IsCoherent B S hS V.1 V.2 F)
    (hs : supportOfSheaf B S hS V.1 ((SheafOfModules.toSheaf _).obj F) ⊆ Set.range (ptsMap ι)) :
    ∃ n : ℕ, 1 ≤ n ∧ idealPowSubmodule (kernelIdealSheaf B S hS ι) n F = ⊥ ∧
      ∃ (Fil : ℕ → F.Submodule) (hFil : ∀ j, Fil (j + 1) ≤ Fil j), Fil 0 = ⊤ ∧ Fil n = ⊥ ∧
        ∀ j, IsCoherent B S hS V.1 V.2 (Fil j).toSheafOfModules ∧
          ∃ G : Space.Modules.{u, u} B S hS W.1 W.2, IsCoherent B S hS W.1 W.2 G ∧
            Nonempty (cokernel (DCAG.SheafOfModules.Submodule.homOfLE (hFil j)) ≅
              (modulePushforward B S hS ι).obj G) := by
  sorry

/-- **Lemma A.10** (`lem:length`).  The conclusion is `HasFibreIndexOne g x`: the fibre of `g`
over the spectrum of the residue field of `x` has index `1`.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring with closed point $s$.
Consider a proper morphism $g\colon V \to \operatorname{Spec}(R)$ of algebraic spaces. Suppose that
there exists an object $B \in D^b_{\operatorname{coh},|g|^{-1}(\{s\})}(V)$ such that
$\mathbf{R}\Gamma(V, B) \cong k$ in $D(R)$. Then
$d(V \times_{\operatorname{Spec}(R)} \operatorname{Spec}(k)) = 1$." -/
theorem lem_length [IsAffine ((toScheme B S hS).obj U)]
    [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] (g : V ⟶ Affine.space U)
    (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g) {x : Pts (Affine.space U)}
    (hx : IsClosedPt x)
    (h : ∃ E : D B S hS V, DbCohSupported V (ptsMap g ⁻¹' {x}) E ∧
      Nonempty ((Affine.derivedGlobalSections U g).obj E ≅ (DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of Γ((toScheme B S hS).obj U, ⊤)
          (IsLocalRing.ResidueField Γ((toScheme B S hS).obj U, ⊤))))) :
    HasFibreIndexOne g x := by
  sorry

/-- **Proposition A.11** (`prop:index-tests`), (a): a monomorphism from the spectrum of an
algebraically closed field represents `x`.

Source statement: "Assume [Setup A.1]. Pick $x \in |X|$. Suppose that one of the following
conditions holds: (a) the residue field $\kappa(x)$ is algebraically closed [...] Then $d(Y
\times_X \operatorname{Spec}(\kappa(x))) = 1$."

The spaces need not be Noetherian. -/
theorem prop_index_tests_closed {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f)
    {x : Pts X} {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom]
    [IsAlgClosed r.carrier] : HasFibreIndexOne f x := by
  sorry

/-- **Proposition A.11** (`prop:index-tests`), (a), the example.  The spectrum of `k` is the
algebraic space `fieldSpace hS hk σ`, and `X` is Noetherian and locally of finite type over it.

Source statement: "the residue field $\kappa(x)$ is algebraically closed (e.g. if $X$ is of finite
type over an algebraically closed field and $x$ is a closed point)" -/
theorem prop_index_tests_closed_example {k : Type u} [Field k] [IsAlgClosed k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} (hX : IsNoetherianSpace X)
    {g : X ⟶ fieldSpace hS hk σ} (hg : IsLocallyOfFiniteType B S hS g.hom) {x : Pts X}
    (hx : IsClosedPt x) {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom] :
    IsAlgClosed r.carrier := by
  sorry

/-- **Proposition A.11** (`prop:index-tests`), (b).  The dimension is that of the fibre over any
morphism from the spectrum of a field that represents `x`; it does not depend on the choice.

Source statement: "Assume [Setup A.1]. Pick $x \in |X|$. Suppose that one of the following
conditions holds: [...] (b) the fiber $Y \times_X \operatorname{Spec}(\kappa(x))$ has dimension
at most two; [...] Then $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$." -/
theorem prop_index_tests_dim {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {x : Pts X} {r : Representative X} (hr : r.Represents x)
    (h2 : dimension B S hS (pullback f r.hom).1 (pullback f r.hom).2 ≤ 2) :
    HasFibreIndexOne f x := by
  sorry

/-- **Proposition A.11** (`prop:index-tests`), (c).

Source statement: "Assume [Setup A.1]. Pick $x \in |X|$. Suppose that one of the following
conditions holds: [...] (c) the algebraic space $X$ is regular at $x$. Then $d(Y \times_X
\operatorname{Spec}(\kappa(x))) = 1$." -/
theorem prop_index_tests_regular {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {x : Pts X} (hx : IsRegularAt B S hS X.1 x) :
    HasFibreIndexOne f x := by
  sorry

end IndexTests

section CompleteLocalRings

open IsLocalRing

attribute [local instance] pointTopology

variable {f : Y ⟶ X} {Z : Set (Pts X)}

/-- **Theorem 5.10** (`thm:global-from-complete`); the closed subset `T` of the source is `Z`.

Source statement: "Let $X$ be a Noetherian algebraic space and $T \subseteq |X|$ be a closed subset.
Consider a proper morphism $f\colon Y \to X$ such that $Y$ is a regular Noetherian algebraic space
and $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Suppose that, for every
$x \in T$ at which $X$ is not regular, there exist a scheme $U$, an étale morphism
$b\colon U \to X$, and a point $u \in U$ with $|b|(u) = x$ such that the ring
$\widehat{(\widehat{\mathcal{O}_{U,u}})^{\textrm{sh}}}$ has property $(\textrm{FF})$. Then
$\Phi^T_f$ is fully faithful with dense image. Moreover, if
$d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every point $x \in T$, then $\Phi^T_f$ is an
equivalence."

The space `Y` is Noetherian because `f` is proper, and the property is asked for one strict
henselization, which is weaker than asking for all. -/
theorem thm_global_from_complete (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (hY : IsRegularSpace Y) (h : IsStructureUnitIso f) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ (U : BigFppfOver B S hS) (b : yonedaSpace B S hS U ⟶ X)
        (_ : Space.IsEtale B S hS b.hom) (u : (BigFppfOver.toScheme B S hS).obj U),
        ptsMap b ((pointsEquivScheme B S hS U).symm u) = z ∧
          HasFullyFaithfulDirectImagesAfterCompletion B S hS
            (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) := by
  sorry

/-! ### Section 11: algebraic spaces -/

/-- **Reminder 11.1** (`remind:spaces-local`), regularity.  The assertions before it are those of
Lemma 2.18 (5), stated above.

Source statement: "Let $X$ be a Noetherian algebraic space. Pick $x \in |X|$ and a geometric point
$\overline{x}$ of $X$ lying over $x$. [...] Hence, $X$ is regular at $x$ if, and only if,
$\widehat{\mathcal{O}_{X,\overline{x}}}$ is." -/
theorem remind_spaces_local_regularity (hX : IsNoetherianSpace X)
    (x : GeometricPoint B S hS X.1) :
    IsRegularAt B S hS X.1 x.image ↔ IsRegularLocalRing (AdicCompletion
      (maximalIdeal (Space.etaleLocalRing B S hS X.1 x)) (Space.etaleLocalRing B S hS X.1 x)) := by
  sorry

/-- **Lemma 11.4** (`lem:index-eq`); the spectrum of `A` is the object `T` of the site, and `s` is
its closed point.

Source statement: "Let $(A,\mathfrak{m},k)$ be a Noetherian local ring such that $\widehat{A}$ has
property $(\textrm{EQ})$. Consider a proper morphism $g\colon Y \to \operatorname{Spec}(A)$ such
that $Y$ is a regular Noetherian algebraic space and $g$ satisfies
$\mathcal{O}_{\operatorname{Spec}(A)} \cong \mathbf{R}g_\ast\mathcal{O}_Y$. Then
$d(Y \times_{\operatorname{Spec}(A)} \operatorname{Spec}(k)) = 1$." -/
theorem lem_index_eq {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {T : BigFppfOver B S hS} {g : Y ⟶ yonedaSpace B S hS T}
    {s : Pts (yonedaSpace B S hS T)}
    (H : HasEquivalenceDirectImages B S hS (AdicCompletion (maximalIdeal A) A))
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of A)) (hg : IsProperHom g)
    (hY : IsRegularSpace Y) (h : IsStructureUnitIso g) (hs : IsClosedPt s) :
    HasFibreIndexOne g s := by
  sorry

/-- **Theorem 11.8** (`thm:spaces-main`).  The hypothesis is that, for every point `z` of `Z` at
which `X` is not regular, the completed étale local ring at some geometric point `x` over `z` has
property (FF); that the choice of `x` does not matter is the next statement.  The space `Y` is
Noetherian because `f` is proper.

Source statement: "Let $X$ be a Noetherian algebraic space. Consider a proper morphism
$f\colon Y \to X$ with $Y$ a regular Noetherian algebraic space and
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Suppose that $Z \subseteq |X|$ is a closed
subset. Assume further that, for every point $x \in Z$ at which $X$ is not regular,
$\widehat{\mathcal{O}_{X,\overline{x}}}$ has property $(\textrm{FF})$ for some, equivalently every,
geometric point $\overline{x}$ lying over $x$. Then $\Phi^Z_f$ is fully faithful with dense image.
Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in Z$ (e.g. if every
$x \in Z$ satisfies one of the conditions of [Proposition A.11]), then $\Phi^Z_f$ is an
equivalence." -/
theorem thm_spaces_main (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hY : IsRegularSpace Y)
    (h : IsStructureUnitIso f) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ x : GeometricPoint B S hS X.1, x.image = z ∧ HasFullyFaithfulDirectImagesAt x) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) := by
  sorry

/-- **Theorem 11.8** (`thm:spaces-main`), the words "for some, equivalently every, geometric point
$\overline{x}$ lying over $x$": property (FF) for the completed étale local ring at a geometric
point depends only on the point of `X` under it. -/
theorem thm_spaces_main_geometric_points {x x' : GeometricPoint B S hS X.1}
    (h : x.image = x'.image) :
    HasFullyFaithfulDirectImagesAt x ↔ HasFullyFaithfulDirectImagesAt x' := by
  sorry

/-- **Theorem 11.14 (1)** (`thm:spaces-singular-ff`); the morphism `h` of the source is `g`.  This
statement is part (1) of the theorem.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces with
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Suppose that there exist a regular Noetherian
algebraic space $Y^\prime$ and a proper morphism $h\colon Y^\prime \to Y$ with
$\mathcal{O}_Y \cong \mathbf{R}h_\ast\mathcal{O}_{Y^\prime}$ (e.g. if $Y$ is regular or a scheme
covered by open subschemes of klt type [...]). Consider a closed subset $Z \subseteq |X|$. [...]
Suppose that, for every point $x \in Z$ at which $X$ is not regular,
$\widehat{\mathcal{O}_{X,\overline{x}}}$ has property $(\textrm{FF})$ for some, equivalently every,
geometric point $\overline{x}$ lying over $x$. Then $\Phi^Z_f$ is fully faithful with dense image.
Moreover, if $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in Z$, then $\Phi^Z_f$
is an equivalence." -/
theorem thm_spaces_singular_ff (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {Y' : AlgebraicSpaces B S hS} {g : Y' ⟶ Y} (hg : IsProperHom g)
    (hY' : IsRegularSpace Y') (hg' : IsStructureUnitIso g) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ x : GeometricPoint B S hS X.1, x.image = z ∧ HasFullyFaithfulDirectImagesAt x) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) := by
  sorry

end CompleteLocalRings

/-! ### Section 8: birational morphisms and the condition on the unit -/

section BirationalMorphisms

variable {Z X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {c : X' ⟶ X} {f' : Y' ⟶ X'} {c' : Y' ⟶ Y}
  {T V : BigFppfOver B S hS}

/-- **Lemma 8.9** (`lem:unit-permanence`), (1): if `b : Z ⟶ Y` satisfies `𝒪_Y ≅ Rb_*𝒪_Z`, then
`f : Y ⟶ X` satisfies `𝒪_X ≅ Rf_*𝒪_Y` if and only if `f ∘ b` satisfies `𝒪_X ≅ R(f ∘ b)_*𝒪_Z`.

Source statement: "Let $b\colon Z \to Y$ be a proper morphism of Noetherian algebraic spaces such
that $\mathcal{O}_Y \cong \mathbf{R}b_\ast\mathcal{O}_Z$. Then $f$ satisfies
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ if, and only if, $f \circ b$ satisfies
$\mathcal{O}_X \cong \mathbf{R}(f \circ b)_\ast\mathcal{O}_Z$."

It is not needed that `f` and `b` are proper and that the algebraic spaces are Noetherian. -/
theorem lem_unit_permanence_composite {b : Z ⟶ Y} (hb : IsStructureUnitIso b) (f : Y ⟶ X) :
    IsStructureUnitIso (b ≫ f) ↔ IsStructureUnitIso f := by
  sorry

/-- **Lemma 8.9** (`lem:unit-permanence`), (2), the first assertion: for a cartesian square with `f`
proper and `c : X' ⟶ X` flat, if `f` satisfies `𝒪_X ≅ Rf_*𝒪_Y`, then the base change `f'` satisfies
`𝒪_{X'} ≅ Rf'_*𝒪_{Y'}`.

Source statement: "Let $c\colon X^\prime \to X$ be a flat morphism of Noetherian algebraic spaces.
Denote by $f^\prime\colon Y \times_X X^\prime \to X^\prime$ the base change of $f$ along $c$. If $f$
satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$, then $f^\prime$ satisfies
$\mathcal{O}_{X^\prime} \cong \mathbf{R}(f^\prime)_\ast\mathcal{O}_{Y \times_X X^\prime}$."

It is not needed that the algebraic spaces are Noetherian. -/
theorem lem_unit_permanence_flat (sq : IsPullback c' f' f c) (hf : IsProperHom f)
    (hc : IsFlatHom c) (h : IsStructureUnitIso f) : IsStructureUnitIso f' := by
  sorry

/-- **Lemma 8.9** (`lem:unit-permanence`), (2), the converses: for a cartesian square with `f`
proper and `c : X' ⟶ X` flat and surjective, `f` satisfies `𝒪_X ≅ Rf_*𝒪_Y` if and only if the base
change `f'` satisfies `𝒪_{X'} ≅ Rf'_*𝒪_{Y'}`.

Source statement: "If $c$ is surjective and \'{e}tale, then the converse holds. If $c$ is the
morphism $\operatorname{Spec}(B^\prime) \to \operatorname{Spec}(B)$ induced by a faithfully flat
ring homomorphism $B \to B^\prime$, then the converse also holds."

Both are flat and surjective morphisms.  It is not needed that the algebraic spaces are
Noetherian. -/
theorem lem_unit_permanence_flat_converses (sq : IsPullback c' f' f c)
    (hf : IsProperHom f) (hc : IsFlatHom c) (hs : Space.IsSurjective B S hS c.hom) :
    IsStructureUnitIso f' ↔ IsStructureUnitIso f := by
  sorry

/-- **Lemma 8.9** (`lem:unit-permanence`), (3): a proper morphism `f : Y ⟶ X` to a scheme satisfies
`𝒪_X ≅ Rf_*𝒪_Y` if and only if for every point `p` of `X` the projection
`Y ×_X Spec 𝒪_{X,p} ⟶ Spec 𝒪_{X,p}` satisfies the same condition.

Source statement: "Suppose that $X$ is a scheme. Then $f$ satisfies
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ if, and only if, for every $x \in X$, the unit
of the projection
$Y \times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to \operatorname{Spec}(\mathcal{O}_{X,x})$ is an
isomorphism."

It is not needed that `X` and `Y` are Noetherian. -/
theorem lem_unit_permanence_points {T : BigFppfOver B S hS}
    (f : Y ⟶ yonedaSpace B S hS T) (hf : IsProperHom f) :
    IsStructureUnitIso f ↔ ∀ p : (BigFppfOver.toScheme B S hS).obj T,
      IsStructureUnitIso (pullback.snd f (stalkHom T p)) := by
  sorry

/-- **Lemma 8.9** (`lem:unit-permanence`), (4): let `h : V ⟶ T` be a morphism from a Noetherian
normal scheme to the spectrum of a local ring `R = Γ(T, 𝒪_T)` that satisfies `𝒪_T ≅ Rh_*𝒪_V`.  Then
`V` is integral and `R` is a normal domain.

Source statement: "Suppose that $X = \operatorname{Spec}(R)$ for a local ring $R$. Moreover, suppose
that $Y$ is a normal scheme and that $f$ satisfies
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Then $Y$ is integral and $R$ is a normal
domain."

It is not needed that `f` is proper and that `X` is Noetherian. -/
theorem lem_unit_permanence_normal (h : V ⟶ T)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsLocalRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsNormal ((BigFppfOver.toScheme B S hS).obj V)]
    (hu : IsStructureUnitIso (schemeSpaceMap h)) :
    IsIntegral ((BigFppfOver.toScheme B S hS).obj V) ∧
      IsDomain Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) ∧
      IsIntegrallyClosed Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) := by
  sorry

/-- **Lemma 8.13** (`lem:spaces-pullback-regular`): for a morphism `a : V ⟶ W` of Noetherian
algebraic spaces with `W` regular and a set `T` of points of `W`, the derived pullback `La^*` maps
`D^b_{coh,T}(W)` into `D^b_{coh,|a|⁻¹(T)}(V)`.

Source statement: "Let $a\colon V \to W$ be a proper morphism of Noetherian algebraic spaces with
$W$ regular. Suppose that $T \subseteq |W|$ is a closed subset. Then $\mathbf{L}a^\ast$ maps
$D^b_{\operatorname{coh},T}(W)$ into $D^b_{\operatorname{coh},|a|^{-1}(T)}(V)$."

It is not needed that `a` is proper and that `T` is closed. -/
theorem lem_spaces_pullback_regular {V W : AlgebraicSpaces B S hS} (a : V ⟶ W)
    (hW : IsNoetherianSpace W)
    (hV : IsNoetherianSpace V) (hreg : IsRegularSpace W) {T : Set (Pts W)} {E : D B S hS W}
    (hE : DbCohSupported W T E) : DbCohSupported V (ptsMap a ⁻¹' T) ((pull a).obj E) := by
  sorry

end BirationalMorphisms

end

/-! ### Section 8: blow-ups and dualizing complexes of schemes -/

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

section BlowUp

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- **Reminder 8.6** (`remind:blow-up`), the first claim: the blow-up of a Noetherian scheme in a
closed subscheme `C` is projective and an isomorphism over the complement of `C`.

Source statement: "Let $b\colon X^\prime \to X$ be the blow-up of a Noetherian scheme $X$ along a
closed subscheme $C$. Then $b$ is projective and an isomorphism over $X \setminus C$." -/
theorem remind_blow_up [IsNoetherian X] :
    IsProjective (blowUpToBase I) ∧ IsIso (blowUpToBase I ∣_ I.support.compl) := by
  sorry

/-- **Reminder 8.6** (`remind:blow-up`), the exceptional divisor: the inverse image of `C` in the
blow-up `X'` is an effective Cartier divisor, and its complement is scheme theoretically dense and
dense.

Source statement: "Moreover, $C \times_X X^\prime$ is an effective Cartier divisor on $X^\prime$.
Its complement is scheme theoretically dense, and hence dense."

It is not needed that `X` is Noetherian. -/
theorem remind_blow_up_exceptional_divisor :
    DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (blowUpToBase I)) ∧
      Scheme.Opens.IsSchemeTheoreticallyDense (I.comap (blowUpToBase I)).support.compl ∧
      Dense (blowUpToBase I ⁻¹ᵁ I.support.compl : Set (blowUp I)) := by
  sorry

/-- **Reminder 8.6** (`remind:blow-up`), the last claims: the blow-up in a nowhere dense closed
subscheme `C` is projective and birational.  The complement of `C` is dense in `X`, its inverse
image is dense in `X'`, and the blow-up is an isomorphism over it.

Source statement: "Hence, if $C$ is nowhere dense, then $b$ is projective and birational. In this
case, $X \setminus C$ serves as the dense open subset $U$ of \Cref{def:birational-morphism}."

Birational is meant in the sense of [Stacks, Tag 01RO]; for proper morphisms of Noetherian schemes,
`rem_birational_schemes` compares this with Definition 8.2. -/
theorem remind_blow_up_birational [IsNoetherian X] (hI : IsNowhereDense (I.support : Set X)) :
    IsProjective (blowUpToBase I) ∧ IsBirational (blowUpToBase I) ∧
      Dense (I.support.compl : Set X) ∧
      Dense (blowUpToBase I ⁻¹ᵁ I.support.compl : Set (blowUp I)) ∧
      IsIso (blowUpToBase I ∣_ I.support.compl) := by
  sorry

end BlowUp

section ProperMorphisms

/-- **Remark 8.19** (`rem:birational-definitions`), first claim: for a proper birational morphism
`h : Y ⟶ W` from a reduced scheme to a normal locally Noetherian scheme, `𝒪_W ⟶ h_*𝒪_Y` is an
isomorphism, that is, bijective on the sections over every open subset.

Source statement: "Let $h\colon \widetilde{X} \to X$ be a proper birational morphism of Noetherian
schemes.  Suppose that $X$ is normal and $\widetilde{X}$ is reduced.  Then
$\mathcal{O}_X \to h_\ast\mathcal{O}_{\widetilde{X}}$ is an isomorphism."

Birational is meant in the sense of [Stacks, Tag 01RO], as in `rem_birational_schemes`. -/
theorem rem_birational_definitions_structure_sheaf {W Y : Scheme.{u}} {h : Y ⟶ W}
    (hh : IsBirational h) [IsProper h] [IsLocallyNoetherian W] [IsNormal W] [IsReduced Y]
    (U : W.Opens) : IsIso (h.app U) := by
  sorry

/-- **Remark A.8** (`rem:cd2-shen-sun`), the converse: let `g : V ⟶ S` be a proper morphism to a
locally Noetherian scheme such that `R^i g_*G = 0` for every coherent module `G` and every `i > d`.
Then the fibres of `g` have dimension at most `d`.

Source statement: "Conversely, let $g\colon V \to S$ be a proper morphism of Noetherian schemes such
that $\mathbf{R}^ig_\ast\mathcal{G} = 0$ for every coherent $\mathcal{O}_V$-module $\mathcal{G}$ and
every $i > 2$.  Then $\dim (V \times_S \operatorname{Spec}(\kappa(s))) \leq 2$ for every $s \in S$."

This is the case `d = 2`, for modules on the Zariski site. -/
theorem rem_cd2_shen_sun_converse {V S : Scheme.{u}} (g : V ⟶ S) [IsProper g]
    [IsLocallyNoetherian S] {d : ℕ}
    (h : ∀ (G : V.Modules), G.IsCoherent → ∀ i : ℕ, d < i →
      Limits.IsZero (((Scheme.Modules.pushforward g).rightDerived i).obj G)) (s : S) :
    g.fiberDimension s ≤ d := by
  sorry

end ProperMorphisms

section Dualizing

open DCAG.Duality CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Lemma 8.10** (`lem:unit-generic-dualizing`), the first claim: let `S` be a Noetherian scheme
with a dualizing complex `K` and `g : Z ⟶ S` be a proper morphism.  Then `g^!K` is a dualizing
complex on `Z`.

Source statement: "Let $S$ be a Noetherian scheme with a dualizing complex $\omega^\bullet_S$.
Consider a proper morphism $g\colon Z \to S$ of schemes with $Z$ regular. Then
$g^!\omega^\bullet_S$ is a dualizing complex on $Z$."

The functor `g^!` is AxiomMath's `DCAG.Duality.schemeShriek`, formed with any compactification `j`
of `g`.  It is not needed that `Z` is regular. -/
theorem lem_unit_generic_dualizing {S Z : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] (g : Z ⟶ S)
    [IsProper g] (j : CompactificationOf (Over.mk (ftsHomToBase g).left))
    (K : quasiCoherentDerivedCategory S) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((schemeShriek (ftsHomToBase g) j).obj K).obj := by
  sorry

/-- **Lemma 8.10** (`lem:unit-generic-dualizing`), second claim: let `S` be a Noetherian scheme with
a dualizing complex `K`, let `g : Z ⟶ S` be a proper morphism with `Z` regular, and let `Z₀` be the
connected component of `z ∈ Z`.  Then there are an invertible `𝒪_{Z₀}`-module `L` and an integer `m`
such that the restriction of `g^!K` to `Z₀` is isomorphic to `L[m]`.

Source statement: "Let $S$ be a Noetherian scheme with a dualizing complex $\omega^\bullet_S$.
Consider a proper morphism $g\colon Z \to S$ of schemes with $Z$ regular. Then
$g^!\omega^\bullet_S$ is a dualizing complex on $Z$. Moreover, for every connected component $Z_0$
of $Z$, there exist an invertible $\mathcal{O}_{Z_0}$-module $\omega$ and an integer $m$ such that
the restriction of $g^!\omega^\bullet_S$ to $Z_0$ is isomorphic to $\omega[m]$."

The first claim is AxiomMath's `DCAG.Duality.isDualizingComplex_upperShriek_obj`
([Stacks, Tag 0AA3]).  The functor `g^!` is AxiomMath's `DCAG.Duality.schemeShriek`, formed with
any compactification `j` of `g`.  The component `Z₀` is given as the open subset whose underlying
set is the connected component of `z`; every connected component is open, as `Z` is Noetherian. -/
theorem lem_unit_generic_dualizing_components {S Z : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] (hZ : IsRegular Z) (g : Z ⟶ S) [IsProper g]
    (j : CompactificationOf (Over.mk (ftsHomToBase g).left))
    (K : quasiCoherentDerivedCategory S) (hK : IsDualizingComplex K.obj)
    (Z₀ : Z.Opens) (z : Z) (hZ₀ : (Z₀ : Set Z) = connectedComponent z) :
    ∃ (L : Z₀.toScheme.Modules) (m : ℤ),
      SheafOfModules.IsInvertible Z₀.toScheme.sheaf.obj Z₀.toScheme.ringCatSheaf.property L ∧
      Nonempty ((Scheme.Modules.restrictFunctor Z₀.ι).mapDerivedCategory.obj
        ((schemeShriek (ftsHomToBase g) j).obj K).obj ≅
          ((DerivedCategory.singleFunctor Z₀.toScheme.Modules 0).obj L)⟦m⟧) := by
  sorry

end Dualizing

end

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe w u

/-! ### Section 9: relatively nef and relatively big divisors -/

section RelativeDivisors

variable {W X Y : Scheme.{u}} [IsNormal Y] [AlgebraicGeometry.IsNoetherian Y]

/-- **Remark 9.5 (3)** (`rem:vanishing-divisors`), divisors on the source of a birational morphism.

Source statement: "Let $h\colon Y \to W$ be a proper morphism. If $h$ is birational, then every
$\mathbb{Q}$-Cartier divisor on $Y$ is $h$-big."

It is enough that `W` has finitely many irreducible components, and that `h` is birational; in the
source `h` is also proper.  The scheme `Y` is normal and Noetherian, as for every
$\mathbb{Q}$-divisor of the source. -/
theorem rem_vanishing_divisors_nef_big [Finite (irreducibleComponents W)] {h : Y ⟶ W}
    (hh : IsBirational h) {D : AlgebraicCycle Y ℚ} (hD : IsRatCartier D) :
    IsRelativelyBig h D := by
  sorry

/-- **Remark 9.5 (3)** (`rem:vanishing-divisors`), pullbacks of nef divisors: the pullback of a
`π`-nef divisor under a proper birational morphism `h` is $(\pi \circ h)$-nef and `h`-nef.

Source statement: "Next, let $h\colon Y \to W$ and $\pi\colon W \to X$ be proper morphisms of
Noetherian schemes. Suppose that $Y$ and $W$ are normal, $h$ is birational, and $M$ is a $\pi$-nef
$\mathbb{Q}$-Cartier divisor on $W$. Then $h^\ast M$ is $(\pi \circ h)$-nef and $h$-nef."

It is not needed that `X` is Noetherian. -/
theorem rem_vanishing_divisors_nef [IsNormal W] [AlgebraicGeometry.IsNoetherian W] (h : Y ⟶ W)
    (π : W ⟶ X) [IsProper h] [IsProper π] (hh : IsBirational h) {M : AlgebraicCycle W ℚ}
    (hM : IsRatCartier M) (hπ : IsRelativelyNef π M) :
    IsRelativelyNef (h ≫ π) (ratCartierPullback h hh.isMaximallyDominating hM) ∧
      IsRelativelyNef h (ratCartierPullback h hh.isMaximallyDominating hM) := by
  sorry

end RelativeDivisors

/-! ### Section 9: dualizing complexes -/

section DualizingComplexes

open DCAG.Duality

section

attribute [local instance] HasDerivedCategory.standard

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing-complexes`), uniqueness of dualizing complexes
on a connected scheme.

Source statement: "On a connected Noetherian scheme, a dualizing complex is unique up to tensoring
with an invertible sheaf and shifting".

The scheme is only locally Noetherian; the invertible sheaf is placed in degree `m`, so the shift is
by `-m`. -/
theorem remind_vanishing_dualizing_complexes_uniqueness {W : Scheme.{u}} [IsLocallyNoetherian W]
    [ConnectedSpace W] (K K' : DerivedCategory W.Modules)
    (hK : DCAG.Duality.IsDualizingComplex K) (hK' : DCAG.Duality.IsDualizingComplex K') :
    letI := Scheme.Modules.derivedMonoidal W
    ∃ (m : ℤ) (ℒ : W.Modules), DCAG.SheafOfModules.Tensor.IsInvertibleModule W.sheaf ℒ ∧
      Nonempty (K' ≅ MonoidalCategory.tensorObj K
        ((DerivedCategory.singleFunctor W.Modules m).obj ℒ)) := by
  sorry

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing-complexes`), stalks: the stalk of a dualizing
complex at a point is a dualizing complex of the local ring.

Source statement: "The stalk of a dualizing complex at a point is a dualizing complex of the local
ring." -/
theorem remind_vanishing_dualizing_complexes_stalks {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : DCAG.Duality.IsDualizingComplex K) (x : X) :
    Dualizing.IsDualizingComplex ((modulesStalkFunctor x).mapDerivedCategory.obj K) := by
  sorry

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing-complexes`), regular local rings: a dualizing
complex of a regular local ring `A` is isomorphic to `A`, placed in one degree.

Source statement: "A dualizing complex of a regular local ring $A$ is isomorphic to $A[n]$ for an
integer $n$."

The integer of the print is the negative of the degree here. -/
theorem remind_vanishing_dualizing_complexes_regular_local_rings {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : Dualizing.IsDualizingComplex K) :
    ∃ n : ℤ, Nonempty (K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj
      (ModuleCat.of A A)) := by
  sorry

end

section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {Y W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing-complexes`), the twisted inverse image of a
dualizing complex is a dualizing complex.

Source statement: "Let $W$ be a Noetherian scheme with a dualizing complex $\omega^\bullet_W$ and
$g\colon Y \to W$ be a separated morphism of finite type.  Then $g^!\omega^\bullet_W$ is a dualizing
complex on $Y$."

The functor `g^!` is AxiomMath's `DCAG.Duality.schemeShriek` ([Stacks, Tag 0A9Y]), formed with any
compactification `j` of `g`. -/
theorem remind_vanishing_dualizing_complexes_shriek (g : Y ⟶ W) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] (j : CompactificationOf (Over.mk g))
    (K : quasiCoherentDerivedCategory W) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((schemeShriek (ftsHomToBase g) j).obj K).obj := by
  sorry

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing-complexes`), the twisted inverse image of a
dualizing complex along a proper morphism `g`, where `g^!` is the right adjoint of the derived
direct image.

Source statement: "Then $g^!\omega^\bullet_W$ is a dualizing complex on $Y$."

The scheme `Y` is Noetherian since `g` is of finite type; it is an assumption because `g^!` is
formed for quasi-compact, quasi-separated schemes. -/
theorem remind_vanishing_dualizing_complexes_shriek_proper [AlgebraicGeometry.IsNoetherian Y]
    (g : Y ⟶ W) [IsProper g] (K : quasiCoherentDerivedCategory W)
    (hK : IsDualizingComplex K.obj) : IsDualizingComplex ((properShriek g).obj K).obj := by
  sorry

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing-complexes`), the twisted inverse image
along an étale morphism `g`.

Source statement: "If $g$ is étale, then $g^! \cong \mathbf{L}g^\ast$".

The isomorphism is one of functors on the bounded below complexes with quasi-coherent cohomology,
for each compactification `j` of `g`. -/
theorem remind_vanishing_dualizing_complexes_etale (g : Y ⟶ W) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] [Etale g] (j : CompactificationOf (Over.mk g)) :
    Nonempty ((ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W ⥤ _) ⋙
        schemeShriek (ftsHomToBase g) j ≅
      (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W ⥤ _) ⋙
        quasiCoherentDerivedPullback' g) := by
  sorry

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing-complexes`), the twisted inverse image along a
composition.

Source statement: "For a separated morphism of finite type $f\colon Y^\prime \to Y$, we have
$(g \circ f)^! \cong f^! \circ g^!$".

The morphisms `f` and `g` are any morphisms of schemes separated and of finite type over a
Noetherian scheme `S`; the source has `S = W`, the target of `g`.  The isomorphism is one of
functors on the bounded below complexes with quasi-coherent cohomology, for all compactifications
of $g \circ f$, `f` and `g`. -/
theorem remind_vanishing_dualizing_complexes_composition {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] {Y' Y Z : FTS S} (f : Y' ⟶ Y) (g : Y ⟶ Z)
    (k : CompactificationOf (Over.mk (f ≫ g).left)) (j : CompactificationOf (Over.mk f.left))
    (i : CompactificationOf (Over.mk g.left)) :
    Nonempty (compactificationUpperShriek (f ≫ g) k ≅
      upperShriekPlusAtModel i ⋙ compactificationUpperShriek f j) := by
  sorry

end

end DualizingComplexes

/-! ### Section 9: trace maps -/

section FiniteTrace

open DCAG.Duality DCAG.AlgebraicGeometry.DerivedAffinePushforward

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- **Reminder 9.7 (2)** (`remind:vanishing-dualizing-trace`), finite morphisms.

Source statement: "Suppose that $g$ is finite.  Then $\mathbf{R}g_\ast g^!M \cong
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}_{\mathcal{O}_W}(g_\ast\mathcal{O}_Y, M)$ as
complexes of $g_\ast\mathcal{O}_Y$-modules.  Moreover, $\operatorname{Tr}_{g,M}$ is induced by
$\mathcal{O}_W \to g_\ast\mathcal{O}_Y$."

The isomorphism `e` is one in $D(g_*\mathcal{O}_Y)$.  The trace map is `e`, over $\mathcal{O}_W$,
followed by the counit of the adjunction between restriction of scalars and
$\mathbf{R}\mathcal{H}om(g_*\mathcal{O}_Y, -)$, which is evaluation at one, the map induced by
$\mathcal{O}_W \to g_*\mathcal{O}_Y$.  AxiomMath has $\mathbf{R}\mathcal{H}om$ on the standard
derived categories and $g^!$ on the locally small ones; the equivalences `structureSheafModelEquiv`
and `pushforwardRingModelEquiv`, the identity on complexes, pass between them. -/
theorem remind_vanishing_dualizing_trace_finite {Y W : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian W] (g : Y ⟶ W) [IsFinite g]
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    ∃ e : (derivedPushforwardOverRing.{u} g).obj ((properShriek g).obj M).obj ≅
        (pushforwardRingModelEquiv g).functor.obj
          ((derivedHomSheaf g).obj ((structureSheafModelEquiv W).inverse.obj M.obj)),
      ((qcqsTrace g).app M).hom =
        (derivedPushforwardOverRingCompRestrictScalarsIso.{u} g).hom.app
            ((properShriek g).obj M).obj ≫
          (scalarRestriction g).mapDerivedCategory.map e.hom ≫
            (scalarRestrictionAdjunctionLS g).counit.app M.obj := by
  sorry

end FiniteTrace

section TraceMaps

open DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- **Reminder 9.7 (2)** (`remind:vanishing-dualizing-trace`), the adjunction: the trace map induces
a bijection between the morphisms $L \to g^!M$ and the morphisms $\mathbf{R}g_*L \to M$.

Source statement: "Let $g\colon Y \to W$ be a proper morphism of Noetherian schemes.  [...]  Given
$M \in D^+_{\operatorname{qc}}(W)$, the counit
$\operatorname{Tr}_{g,M}\colon \mathbf{R}g_\ast g^!M \to M$ is the trace map [...].  The adjunction
bijection $\operatorname{Hom}(L, g^!M) \to \operatorname{Hom}(\mathbf{R}g_\ast L, M)$ is
$\varphi \mapsto \operatorname{Tr}_{g,M} \circ \mathbf{R}g_\ast\varphi$."

The functor `properShriek g` is the right adjoint of $\mathbf{R}g_*$ on $D_{qc}$, and `qcqsTrace g`
is the counit.  It holds for every morphism of quasi-compact and quasi-separated schemes. -/
theorem remind_vanishing_dualizing_trace {Y W : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] [CompactSpace W] [QuasiSeparatedSpace W] (g : Y ⟶ W)
    (L : quasiCoherentDerivedCategory Y) (M : quasiCoherentDerivedCategory W) :
    Function.Bijective fun φ : L ⟶ (properShriek g).obj M ↦
      (pushforwardQCoh g).map φ ≫ (qcqsTrace g).app M := by
  sorry

/-- **Reminder 9.7 (2)** (`remind:vanishing-dualizing-trace`), the functor $g^!$ of a proper
morphism.

Source statement: "The derived direct image
$\mathbf{R}g_\ast\colon D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(W)$ has a right adjoint
[...].  Whenever $g^!$ is defined as in (1), it is the restriction of this right adjoint to
$D^+_{\operatorname{qc}}(W)$ [...]."

The functor `properShriek g` is the right adjoint.  The functor $g^!$ of Reminder 9.7 (1) is
AxiomMath's `DCAG.Duality.compactificationUpperShriek`, on the bounded below complexes, formed
with a compactification `j` of `g`; the isomorphism of functors exists for each `j`.  Both schemes
are separated and of finite type over a Noetherian scheme `S`; the source has `S = W`. -/
theorem remind_vanishing_dualizing_trace_restriction {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] {Y W : FTS S} (g : Y ⟶ W) [IsProper g.left]
    (j : CompactificationOf (Over.mk g.left)) :
    Nonempty (pushforwardQCoh g.left ⊣ properShriek g.left) ∧
      Nonempty (compactificationUpperShriek g j ≅
        (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W.left ⥤ _) ⋙
          properShriek g.left) := by
  sorry

/-- **Lemma 9.8 (1)** (`lem:vanishing-trace-composition`): the trace of a composite is the composite
of the traces.

Source statement: "Let $h\colon Y \to W$ be a proper morphism of Noetherian schemes and
$M \in D^+_{\operatorname{qc}}(W)$.  [...]  Let $g\colon Y^\prime \to Y$ be a proper morphism.  Then
there exists a unique isomorphism $\psi\colon (h \circ g)^!M \to g^!h^!M$ such that
$\operatorname{Tr}_{h \circ g,M} = \operatorname{Tr}_{h,M} \circ
\mathbf{R}h_\ast(\operatorname{Tr}_{g,h^!M}) \circ \mathbf{R}(h \circ g)_\ast\psi$."

The isomorphism $\mathbf{R}(h \circ g)_* \cong \mathbf{R}h_* \circ \mathbf{R}g_*$, an equality in
the print, is written.  The schemes are quasi-compact and quasi-separated, and `M` is any object of
$D_{qc}$. -/
theorem lem_vanishing_trace_composition {Y' Y W : Scheme.{u}} [CompactSpace Y']
    [QuasiSeparatedSpace Y'] [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace W]
    [QuasiSeparatedSpace W] (g : Y' ⟶ Y) (h : Y ⟶ W) (M : quasiCoherentDerivedCategory W) :
    ∃! ψ : (properShriek (g ≫ h)).obj M ≅ (properShriek g).obj ((properShriek h).obj M),
      (qcqsTrace (g ≫ h)).app M = (pushforwardQCoh (g ≫ h)).map ψ.hom ≫
        (pushforwardQCohComp g h).inv.app _ ≫
          (pushforwardQCoh h).map ((qcqsTrace g).app ((properShriek h).obj M)) ≫
            (qcqsTrace h).app M := by
  sorry

/-- **Lemma 9.8 (2)** (`lem:vanishing-trace-flat`): the trace of a proper morphism `h` is compatible
with base change along a flat morphism `p`.

Source statement: "Let $p\colon W^\prime \to W$ be a flat morphism of Noetherian schemes.  Denote by
$p^\prime\colon Y \times_W W^\prime \to Y$ and $h^\prime\colon Y \times_W W^\prime \to W^\prime$ the
projections.  Write $\beta\colon \mathbf{L}p^\ast \circ \mathbf{R}h_\ast \to
\mathbf{R}(h^\prime)_\ast \circ \mathbf{L}(p^\prime)^\ast$ for the flat base change isomorphism.
Suppose that $p$ is an open immersion, or that $W$ and $W^\prime$ are affine.  Then there exists an
isomorphism
$\alpha\colon \mathbf{L}(p^\prime)^\ast h^!M \to (h^\prime)^!\mathbf{L}p^\ast M$ such that
$\mathbf{L}p^\ast\operatorname{Tr}_{h,M} = \operatorname{Tr}_{h^\prime,\mathbf{L}p^\ast M} \circ
\mathbf{R}(h^\prime)_\ast\alpha \circ \beta$."

The fibre product $Y'$ is given by a cartesian square; it is Noetherian since $h'$ is of finite
type.  The hypothesis that `p` is an open immersion or that `W` and $W'$ are affine is not
needed. -/
theorem lem_vanishing_trace_flat {W W' Y Y' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian W'] [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian Y'] {p' : Y' ⟶ Y} {h' : Y' ⟶ W'} {h : Y ⟶ W} {p : W' ⟶ W}
    [IsProper h] [Flat p] (sq : IsPullback p' h' h p) (M : quasiCoherentDerivedCategory W)
    (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    ∃ α : (pullbackQCoh p').obj ((properShriek h).obj M) ≅
        (properShriek h').obj ((pullbackQCoh p).obj M),
      (pullbackQCoh p).map ((qcqsTrace h).app M) =
        baseChangeQCoh sq ((properShriek h).obj M) ≫ (pushforwardQCoh h').map α.hom ≫
          (qcqsTrace h').app ((pullbackQCoh p).obj M) := by
  sorry

/-- **Lemma 9.8 (3)** (`lem:vanishing-trace-iso`): over an open subscheme over which `h` is an
isomorphism, the trace is an isomorphism.

Source statement: "Suppose that $h$ is an isomorphism over an open subscheme $W_1 \subseteq W$.
Then $\operatorname{Tr}_{h,M}|_{W_1}$ is an isomorphism."

The restriction to $W_1$ is the pullback along the open immersion. -/
theorem lem_vanishing_trace_iso {W Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian Y] (h : Y ⟶ W) [IsProper h] (W₁ : W.Opens) [IsIso (h ∣_ W₁)]
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    IsIso ((pullbackQCoh W₁.ι).map ((qcqsTrace h).app M)) := by
  sorry

end TraceMaps

/-! ### Section 9: divisors on normal schemes and strict transforms -/

section Divisors

open Scheme.IdealSheafData (vanishingIdeal)

section

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- **Remark 9.5 (1)** (`rem:vanishing-divisors-regular`), regular functions: a rational function on
a normal scheme is regular on an open subset `U` if and only if its orders at the points of
codimension one of `U` are nonnegative.

Source statement: "Let $W$ be a normal Noetherian scheme and $U \subseteq W$ be an open subscheme.
A rational function $f$ on $U$ is regular on $U$ if, and only if, $\operatorname{ord}_P(f) \geq 0$
for every prime divisor $P$ meeting $U$."

A rational function on `U` is the restriction of one on `W`.  Here and below a prime divisor is
given by its generic point, a point of codimension one. -/
theorem rem_vanishing_divisors_regular (U : W.Opens) (f : W.GenericFunctions) :
    (∃ s : Γ(W, U), ∀ (η : genericPoints W) (hη : η.1 ∈ U), W.presheaf.germ U η.1 hη s = f η) ↔
      ∀ x ∈ U, coheight x = 1 → 0 ≤ W.orderAt f x := by
  sorry

/-- **Remark 9.5 (1)** (`rem:vanishing-divisors-regular`), divisors which are at most zero.

Source statement: "If $D$ is a Weil divisor on $W$ with $D \leq 0$, then
$\mathcal{O}_W(D) \subseteq \mathcal{O}_W$."

The inclusion is one of subsheaves of the sheaf of rational functions: every section of
$\mathcal{O}_W(D)$ over `U` is given by a section of the structure sheaf, which is unique. -/
theorem rem_vanishing_divisors_regular_subsheaf {D : AlgebraicCycle W ℤ} (hD : D ≤ 0)
    {U : W.Opens} {s : Γ(W.genericFunctionsSheaf, U)} (hs : s ∈ divisorSections D U) :
    ∃! r : Γ(W, U), ∀ (η : genericPoints W) (hη : η.1 ∈ U),
      W.presheaf.germ U η.1 hη r = Scheme.genericValues U s η := by
  sorry

end

section

variable {Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y] {T : Set Y} {Z : Closeds Y}

/-- **Remark 9.5 (2)** (`rem:vanishing-divisors-snc`), the local equations of a strict normal
crossings divisor.

Source statement: "Let $Y$ be a regular Noetherian scheme.  A reduced divisor $D$ on $Y$ is a strict
normal crossings divisor if, and only if, it satisfies the following condition.  For every
$y \in Y$, the components of $D$ through $y$ have local equations at $y$ which form part of a
regular system of parameters of $\mathcal{O}_{Y,y}$."

The components of `D` are the closures of the points of the set `T`, and `Z` is the support of `D`.
The regular system of parameters is the list `rs`, and `e` chooses in it a local equation for every
component through `y`. -/
theorem rem_vanishing_divisors_snc (hY : AlgebraicGeometry.IsRegular Y)
    (hT : ∀ t ∈ T, coheight t = 1) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) :
    HasStrictNormalCrossingsSupport Z ↔ ∀ y : Y, ∃ (rs : List (Y.presheaf.stalk y))
      (e : {t : T // t.1 ⤳ y} ↪ Fin rs.length), IsLocalRing.IsRegularSystemOfParametersList rs ∧
        ∀ t : {t : T // t.1 ⤳ y},
          IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y =
            Ideal.span {rs.get (e t)} := by
  sorry

/-- **Remark 9.5 (2)** (`rem:vanishing-divisors-snc`), smaller divisors.

Source statement: "In particular, a reduced divisor whose support is contained in a strict normal
crossings divisor is a strict normal crossings divisor."

The divisors are given as in `rem_vanishing_divisors_snc`. -/
theorem rem_vanishing_divisors_snc_smaller (hY : AlgebraicGeometry.IsRegular Y)
    (hT : ∀ t ∈ T, coheight t = 1) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) {T' : Set Y}
    (hT' : ∀ t ∈ T', coheight t = 1) {Z' : Closeds Y}
    (hZ' : (Z' : Set Y) = ⋃ t ∈ T', closure {t}) (hle : Z' ≤ Z)
    (h : HasStrictNormalCrossingsSupport Z) : HasStrictNormalCrossingsSupport Z' := by
  sorry

end

section StrictTransforms

variable {Y W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W] [IsNormal W] (h : Y ⟶ W) [IsProper h]
  (hh : IsBirational h)

section

variable [AlgebraicGeometry.IsReduced Y]

include hh in
/-- **Lemma 9.6** (`lem:vanishing-strict`), the first claim: a proper birational morphism onto a
normal scheme is an isomorphism over every point of codimension at most one.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism of Noetherian schemes.
Suppose that $W$ is normal and $Y$ is reduced.  Then $U_h$ contains every point of $W$ of
codimension at most one." -/
theorem lem_vanishing_strict {w : W} (hw : coheight w ≤ 1) : w ∈ h.isoOpen := by
  sorry

/-- **Lemma 9.6** (`lem:vanishing-strict`), the strict transform.

Source statement: "Consequently, for every prime divisor $P$ of $W$, there exists a unique prime
divisor $h^{-1}_\ast P$ of $Y$ whose generic point lies in $|h|^{-1}(U_h)$ and maps to the generic
point of $P$.  It is the strict transform of $P$."

The point `strictTransform h hh hw` is the generic point of $h^{-1}_\ast P$. -/
theorem lem_vanishing_strict_transform {w : W} (hw : coheight w = 1) :
    (∃! y : Y, h y ∈ h.isoOpen ∧ h y = w ∧ coheight y = 1) ∧
      h (strictTransform h hh hw) ∈ h.isoOpen ∧ h (strictTransform h hh hw) = w ∧
        coheight (strictTransform h hh hw) = 1 := by
  sorry

/-- **Lemma 9.6** (`lem:vanishing-strict`), the local rings.

Source statement: "Moreover, $h$ induces an isomorphism of the local rings at the two generic
points." -/
theorem lem_vanishing_strict_local_rings {w : W} (hw : coheight w = 1) :
    IsIso (h.stalkMap (strictTransform h hh hw)) := by
  sorry

/-- **Lemma 9.6** (`lem:vanishing-strict`), exceptional prime divisors: the generic point of a prime
divisor of `Y` lies in the exceptional locus if and only if the divisor is not a strict transform.

Source statement: "A prime divisor of $Y$ which is not a strict transform is called $h$-exceptional.
An $h$-exceptional prime divisor is contained in $\operatorname{Exc}(h)$."

The exceptional locus is closed, so a prime divisor is contained in it if its generic point is. -/
theorem lem_vanishing_strict_exceptional {y : Y} :
    h.IsExceptionalPoint y ↔
      coheight y = 1 ∧ ∀ (w : W) (hw : coheight w = 1), y ≠ strictTransform h hh hw := by
  sorry

end

/-- **Lemma 9.6** (`lem:vanishing-strict`), the coefficients of the pullback of a divisor.

Source statement: "If $Y$ is normal, then $\operatorname{coeff}_{h^{-1}_\ast P}(h^\ast D) =
\operatorname{coeff}_P(D)$ for every prime divisor $P$ of $W$ and every $\mathbb{Q}$-Cartier divisor
$D$ on $W$." -/
theorem lem_vanishing_strict_coefficients [AlgebraicGeometry.IsNoetherian Y] [IsNormal Y]
    {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D) {w : W} (hw : coheight w = 1) :
    ratCartierPullback h hh.isMaximallyDominating hD (strictTransform h hh hw) = D w := by
  sorry

end StrictTransforms

section RoundUp

variable {W Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W] [IsNormal W]
  [AlgebraicGeometry.IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
  {N : AlgebraicCycle W ℤ} (hN : IsRatCartier N.toRat) {A : AlgebraicCycle Y ℚ}

/-- **Lemma 9.23** (`lem:vanishing-round-up`), the subsheaves of the sheaf of rational functions: a
rational function `f` on `W` is a section of $\mathcal{O}_W(N)$ over `U` if and only if $h^*f$ is a
section of $\mathcal{O}_Y(\lceil h^*N + A \rceil)$ over $h^{-1}(U)$.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism of normal Noetherian
schemes.  Pick a $\mathbb{Q}$-Cartier Weil divisor $N$ on $W$ and a $\mathbb{Q}$-divisor $A$ on $Y$
whose coefficients are all $> -1$.  Suppose that the coefficients of $A$ at the strict transforms of
the prime divisors of $W$ are $\leq 0$.  Then
$h_\ast\mathcal{O}_Y(\lceil h^\ast N + A \rceil) = \mathcal{O}_W(N)$ as subsheaves of the constant
sheaf of rational functions." -/
theorem lem_vanishing_round_up (hA : ∀ y : Y, coheight y = 1 → -1 < A y)
    (hA' : ∀ (w : W) (hw : coheight w = 1), A (strictTransform h hh hw) ≤ 0) (U : W.Opens)
    (f : W.GenericFunctions) :
    IsDivisorSection (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp (h ⁻¹ᵁ U)
      (h.genericPullback hh.isMaximallyDominating f) ↔ IsDivisorSection N U f := by
  sorry

/-- **Lemma 9.23** (`lem:vanishing-round-up`), the sheaves of modules: there is exactly one
isomorphism $\mathcal{O}_W(N) \cong h_*\mathcal{O}_Y(\lceil h^*N + A \rceil)$ which is the pullback
of rational functions on the sections.

Source statement: "Then $h_\ast\mathcal{O}_Y(\lceil h^\ast N + A \rceil) = \mathcal{O}_W(N)$ as
subsheaves of the constant sheaf of rational functions." -/
theorem lem_vanishing_round_up_sheaves (hA : ∀ y : Y, coheight y = 1 → -1 < A y)
    (hA' : ∀ (w : W) (hw : coheight w = 1), A (strictTransform h hh hw) ≤ 0) :
    ∃! e : divisorSheaf N ≅ (Scheme.Modules.pushforward h).obj
        (divisorSheaf (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp),
      ∀ (U : W.Opens) (s : Γ(divisorSheaf N, U)),
        divisorSheafValues _ (h ⁻¹ᵁ U) (e.hom.app U s) =
          h.genericPullback hh.isMaximallyDominating (divisorSheafValues N U s) := by
  sorry

end RoundUp

end Divisors

/-! ### Section 9: the choice of the canonical divisor -/

section Pairs

open DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {W Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian Y] [IsNormal W] [IsNormal Y]
  {ω ω' : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- **Lemma 9.10** (`lem:vanishing-same-section`), (1).  The scheme `W` need not be excellent or
over $\mathbb{Q}$.  The divisor $K_Y$ of `h`, a dualizing complex `ω` and a rational section `s` is
`canonicalDivisor h hh hω s`, and $s_Y$ is `s.properShriek h hh hω`.

Source statement: "Let $W$ and $\omega^\bullet_W$ be as in [Definition 9.9] and $s$ be a rational
section. Consider a proper birational morphism $h\colon Y \to W$ with $Y$ normal. Then [...] Let
$g\colon Y^\prime \to Y$ be a proper birational morphism with $Y^\prime$ normal. Denote by
$K_{Y^\prime}$ the canonical divisor associated with $h \circ g$, $\omega^\bullet_W$, and $s$. Then
$K_{Y^\prime}$ is the canonical divisor associated with $g$, the dualizing complex
$h^!\omega^\bullet_W$ of $Y$, and its rational section $s_Y$." -/
theorem lem_vanishing_same_section_composition [IsNoetherian Y'] [IsNormal Y'] (g : Y' ⟶ Y)
    (h : Y ⟶ W) [IsProper g] [IsProper h] (hg : IsBirational g) (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    canonicalDivisor (g ≫ h) (hg.comp hh) hω s =
      canonicalDivisor g hg (isDualizingComplex_properShriek h ω hω)
        (s.properShriek h hh hω) := by
  sorry

/-- **Lemma 9.10** (`lem:vanishing-same-section`), (2): the restriction of `ω` to $W_1$ is a
dualizing complex, and the coefficients of the two divisors at the points of $Y \times_W W_1$, the
open subscheme $h^{-1}(W_1)$ of `Y`, are equal.  The restriction of `s` is `s.pullback W₁.ι`.

Source statement: "Let $W_1 \subseteq W$ be an open subscheme. Denote by
$h_1\colon Y \times_W W_1 \to W_1$ the restriction of $h$. The restriction of $s$ consists of its
components at the generic points in $W_1$. Then $K_Y|_{Y \times_W W_1}$ is the canonical divisor
associated with $h_1$, the dualizing complex $\omega^\bullet_W|_{W_1}$, and the restriction of
$s$." -/
theorem lem_vanishing_same_section_open (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (W₁ : W.Opens)
    [IsNoetherian W₁.toScheme] [IsNoetherian (h ⁻¹ᵁ W₁).toScheme] :
    ∃ hω₁ : IsDualizingComplex ((pullbackQCoh W₁.ι).obj ω).obj, ∀ y : (h ⁻¹ᵁ W₁).toScheme,
      canonicalDivisor (h ∣_ W₁) (hh.restrict W₁) hω₁ (s.pullback W₁.ι) y =
        canonicalDivisor h hh hω s y.1 := by
  sorry

/-- **Lemma 9.10** (`lem:vanishing-same-section`), (3), the property to be $\mathbb{Q}$-Cartier.
The $\mathbb{Q}$-divisor $K_W + \Delta$ for a dualizing complex `ω` and a rational section `s` is
`logCanonicalDivisor hω s Δ`.

Source statement: "Let $\Delta$ be a $\mathbb{Q}$-divisor on $W$, not necessarily effective, such
that $K_W+\Delta$ is $\mathbb{Q}$-Cartier. Then $K_W + \Delta$ is $\mathbb{Q}$-Cartier for every
choice of $\omega^\bullet_W$ and $s$." -/
theorem lem_vanishing_same_section_choices (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) (s : RationalSection ω.obj) (s' : RationalSection ω'.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    IsRatCartier (logCanonicalDivisor hω' s' Δ) := by
  sorry

/-- **Lemma 9.10** (`lem:vanishing-same-section`), (3), the discrepancies.  The coefficient of
$K_Y - h^\ast(K_W + \Delta)$ at `y` is `discrepancy h hh hω s hΔ y`, so that the equations for all
`y` say that the divisors are equal.

Source statement: "Moreover, $K_Y - h^\ast(K_W+\Delta)$ does not depend on this choice. Hence,
neither do the discrepancies $a(F,W,\Delta)$." -/
theorem lem_vanishing_same_section_choices_discrepancies (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ω'.obj)
    (s : RationalSection ω.obj) (s' : RationalSection ω'.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ))
    (hΔ' : IsRatCartier (logCanonicalDivisor hω' s' Δ)) (y : Y) :
    discrepancy h hh hω s hΔ y = discrepancy h hh hω' s' hΔ' y := by
  sorry

/-- **Remark 9.11** (`rem:vanishing-pairs-choices`), Definition 9.9 (2): the pairs.  The
discrepancies of Definition 9.9 (4) are in Lemma 9.10 (3).

Source statement: "By [Lemma 9.10 (3)], [Definition 9.9 (2) and (4)–(6)] do not depend on the
choice of $\omega^\bullet_W$ and $s$." -/
theorem rem_vanishing_pairs_choices (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    IsPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ IsRatCartier (logCanonicalDivisor hω s Δ) := by
  sorry

/-- **Remark 9.11** (`rem:vanishing-pairs-choices`), Definition 9.9 (5): the klt pairs.

Source statement: "By [Lemma 9.10 (3)], [Definition 9.9 (2) and (4)–(6)] do not depend on the
choice of $\omega^\bullet_W$ and $s$." -/
theorem rem_vanishing_pairs_choices_klt (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) :
    IsKltPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
      ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
        (hh : IsBirational h) (y : Y), coheight y = 1 → -1 < discrepancy h hh hω s hΔ y := by
  sorry

/-- **Remark 9.11** (`rem:vanishing-pairs-choices`), Definition 9.9 (5): the canonical pairs.

Source statement: "By [Lemma 9.10 (3)], [Definition 9.9 (2) and (4)–(6)] do not depend on the
choice of $\omega^\bullet_W$ and $s$." -/
theorem rem_vanishing_pairs_choices_canonical (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) :
    IsCanonicalPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ (∀ x, Δ x ≤ 1) ∧
      ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
        ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
          (hh : IsBirational h) (y : Y), h.IsExceptionalPoint y →
            0 ≤ discrepancy h hh hω s hΔ y := by
  sorry

/-- **Remark 9.11** (`rem:vanishing-pairs-choices`), Definition 9.9 (6): the schemes of klt type.
To be excellent and over $\mathbb{Q}$ is part of the notion.

Source statement: "By [Lemma 9.10 (3)], [Definition 9.9 (2) and (4)–(6)] do not depend on the
choice of $\omega^\bullet_W$ and $s$." -/
theorem rem_vanishing_pairs_choices_klt_type (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) :
    IsKltType W ↔ IsExcellentOverRat W ∧ ∃ Δ : AlgebraicCycle W ℚ, Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧
      ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
        ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
          (hh : IsBirational h) (y : Y), coheight y = 1 → -1 < discrepancy h hh hω s hΔ y := by
  sorry

end Pairs

/-! ### Section 9: discrepancies -/

section Discrepancies

open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {W Y Y' Y₁ Y₂ : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  [IsNoetherian Y'] [IsNormal Y'] [IsNoetherian Y₁] [IsNormal Y₁] [IsNoetherian Y₂] [IsNormal Y₂]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies-model`), the first claim: a prime divisor and
its strict transform have the same discrepancy.

Source statement: "Let $g\colon Y^\prime \to Y$ be a proper birational morphism with $Y^\prime$
normal and $F$ be a prime divisor of $Y$. [...] Then $a(g^{-1}_\ast F, W,\Delta) = a(F, W,\Delta)$."

The prime divisor `F` is given by its generic point `y`. -/
theorem lem_vanishing_discrepancies_model_strict_transforms (g : Y' ⟶ Y) (h : Y ⟶ W) [IsProper g]
    [IsProper h] (hg : IsBirational g) (hh : IsBirational h) (hgh : IsBirational (g ≫ h))
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} (hy : coheight y = 1) :
    discrepancy (g ≫ h) hgh hω s hΔ (strictTransform g hg hy) = discrepancy h hh hω s hΔ y := by
  sorry

/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies-model`), the second claim: the discrepancy
depends only on the image of the generic point of the prime divisor in `W` and on its local ring
inside the function field.

Source statement: "For $k = 1, 2$, let $h_k\colon Y_k \to W$ be a proper birational morphism with
$Y_k$ normal and $F_k \subseteq Y_k$ be a prime divisor. [...] More generally, if the generic points
of $F_1$ and $F_2$ have the same image $w$ in $W$ and the same local ring inside the function field
of the component of $W$ containing $w$, then $a(F_1, W,\Delta) = a(F_2, W,\Delta)$."

The prime divisors are given by their generic points $y_1$ and $y_2$, and `η` is the generic point
of the component of `W`.  An element `f` of the function field $\mathcal{O}_{W,\eta}$ lies in the
local ring of $Y_k$ at $y_k$ if its pullback to the generic point of the component of $y_k$ comes
from an element `a` of that local ring; the hypothesis `hR` says that these are the same `f` for
$k = 1, 2$. -/
theorem lem_vanishing_discrepancies_model_local_rings (hW : IsExcellentScheme W) (h₁ : Y₁ ⟶ W)
    (h₂ : Y₂ ⟶ W) [IsProper h₁] [IsProper h₂] (hh₁ : IsBirational h₁) (hh₂ : IsBirational h₂)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y₁ : Y₁} {y₂ : Y₂} (hy₁ : coheight y₁ = 1)
    (hy₂ : coheight y₂ = 1) (hy : h₁ y₁ = h₂ y₂) {η : W}
    (hη₁ : h₁ (Y₁.componentGenericPoint y₁) = η) (hη₂ : h₂ (Y₂.componentGenericPoint y₂) = η)
    (hR : ∀ f : W.presheaf.stalk η,
      (∃ a, Y₁.presheaf.stalkSpecializes (Y₁.componentGenericPoint_specializes y₁) a =
        h₁.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη₁) f)) ↔
      ∃ a, Y₂.presheaf.stalkSpecializes (Y₂.componentGenericPoint_specializes y₂) a =
        h₂.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη₂) f)) :
    discrepancy h₁ hh₁ hω s hΔ y₁ = discrepancy h₂ hh₂ hω s hΔ y₂ := by
  sorry

omit [AlgebraicGeometry.IsNoetherian W] [AlgebraicGeometry.IsNoetherian Y₁]
  [AlgebraicGeometry.IsNoetherian Y₂] in
/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies-model`), the last claim: if `W` is separated,
two points with the same local ring inside the function field have the same image in `W`.

Source statement: "If $W$ is separated, then the condition on the image is automatic."

The local rings are compared as in `lem_vanishing_discrepancies_model_local_rings`. -/
theorem lem_vanishing_discrepancies_model_separated [W.IsSeparated] (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W)
    (hh₁ : IsBirational h₁) (hh₂ : IsBirational h₂) {y₁ : Y₁} {y₂ : Y₂} {η : W}
    (hη₁ : h₁ (Y₁.componentGenericPoint y₁) = η) (hη₂ : h₂ (Y₂.componentGenericPoint y₂) = η)
    (hR : ∀ f : W.presheaf.stalk η,
      (∃ a, Y₁.presheaf.stalkSpecializes (Y₁.componentGenericPoint_specializes y₁) a =
        h₁.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη₁) f)) ↔
      ∃ a, Y₂.presheaf.stalkSpecializes (Y₂.componentGenericPoint_specializes y₂) a =
        h₂.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη₂) f)) :
    h₁ y₁ = h₂ y₂ := by
  sorry

/-- **Lemma 9.13 (2)** (`lem:vanishing-discrepancies-snc`): on a regular scheme `W`, the
discrepancies of a divisor with strict normal crossings support and coefficients less than one are
greater than $-1$.

Source statement: "Suppose that $W$ is regular and that $\Delta$ has strict normal crossings support
and all coefficients $< 1$.  Then $a(G, W,\Delta) > -1$ for every prime divisor $G$ of $Y$."

The scheme `W` is excellent, as in the source, and need not be over `ℚ`.  The prime divisor `G` is
given by its generic point `y`. -/
theorem lem_vanishing_discrepancies_snc (hW : AlgebraicGeometry.IsRegular W)
    (hW' : IsExcellentScheme W) (hw : Δ.IsWeilDivisor)
    (hsnc : HasStrictNormalCrossingsSupport Δ.closedSupport) (h1 : ∀ x, Δ x < 1) (h : Y ⟶ W)
    [IsProper h] (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} (hy : coheight y = 1) :
    -1 < discrepancy h hh hω s hΔ y := by
  sorry

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies-one`), the first claim: if the discrepancies
with respect to $(Y, B)$ are greater than $-1$, for $B = h^*(K_W + \Delta) - K_Y$, then
$(W, \Delta)$ is klt.

Source statement: "Assume that $\Delta$ is effective.  Set $B := h^\ast(K_W+\Delta) - K_Y$. Suppose
that $a(G, Y,B) > -1$ for every prime divisor $G$ of every normal scheme proper and birational over
$Y$ [...]. Then $(W,\Delta)$ is klt."

The discrepancies with respect to $(Y, B)$ are taken for the dualizing complex $h^!\omega$ and the
rational section which defines $K_Y$; that $K_Y + B$ is `ℚ`-Cartier is not a condition, and `hB`
may use it. -/
theorem lem_vanishing_discrepancies_one_first_claim (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h)
    (hB : ∀ (hK : IsRatCartier (logCanonicalDivisor (isDualizingComplex_properShriek h ω hω)
        (s.properShriek h hh hω) (crepantDivisor h hh hω s hΔ)))
      (Z : Scheme.{u}) [IsNoetherian Z] [IsNormal Z] (g : Z ⟶ Y) [IsProper g]
      (hg : IsBirational g) (z : Z), coheight z = 1 →
        -1 < discrepancy g hg (isDualizingComplex_properShriek h ω hω)
          (s.properShriek h hh hω) hK z) :
    IsKltPair Δ := by
  sorry

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies-one`), the claim in parentheses: if `Y` is
regular and $B = h^*(K_W + \Delta) - K_Y$ has strict normal crossings support and coefficients less
than one, then $(W, \Delta)$ is klt.

Source statement: "Assume that $\Delta$ is effective.  Set $B := h^\ast(K_W+\Delta) - K_Y$. Suppose
that $a(G, Y,B) > -1$ for every prime divisor $G$ of every normal scheme proper and birational over
$Y$ (e.g. if $Y$ is regular and $B$ has strict normal crossings support and all coefficients
$< 1$).  Then $(W,\Delta)$ is klt." -/
theorem lem_vanishing_discrepancies_one_normal_crossings (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h) (hY : AlgebraicGeometry.IsRegular Y)
    (hsnc : HasStrictNormalCrossingsSupport (crepantDivisor h hh hω s hΔ).closedSupport)
    (h1 : ∀ y, crepantDivisor h hh hω s hΔ y < 1) : IsKltPair Δ := by
  sorry

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies-one`), the criterion with one log resolution
`h` of $(W, \Delta)$.

Source statement: "In particular, $(W,\Delta)$ is klt if, and only if, the following holds for one
log resolution $h$ of $(W,\Delta)$: all coefficients of $\Delta$ are $< 1$, and
$a(F, W,\Delta) > -1$ for every $h$-exceptional $F$."

A log resolution is projective, and hence proper; this is an assumption because the discrepancies
are formed for proper morphisms.  The exceptional prime divisor `F` is given by its generic point
`y`. -/
theorem lem_vanishing_discrepancies_one_log_resolution (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {h : Y ⟶ W} [IsProper h]
    (hh : IsLogResolution h Δ) :
    IsKltPair Δ ↔ (∀ x, Δ x < 1) ∧
      ∀ y, h.IsExceptionalPoint y → -1 < discrepancy h hh.isBirational hω s hΔ y := by
  sorry

/-- **Lemma 9.13 (5)** (`lem:vanishing-discrepancies-local`): discrepancies are unchanged by
restriction to an open subscheme $W_1$ of `W`.

Source statement: "Let $W_1 \subseteq W$ be open and $F$ be a prime divisor of $Y$ meeting
$|h|^{-1}(|W_1|)$. Consider the restriction $Y \times_W W_1 \to W_1$ of $h$. Then the discrepancy of
$F \cap |h|^{-1}(|W_1|)$ with respect to $(W_1,\Delta|_{W_1})$ and this restriction equals $a(F,
W,\Delta)$."

The restriction of `Δ` is the divisor $\Delta_1$ on $W_1$ with the same coefficients.  The
discrepancies on $W_1$ are taken for any dualizing complex $\omega_1$ and any rational section
$s_1$ of it; that the restriction of `h` is birational and that $K_{W_1} + \Delta_1$ is
`ℚ`-Cartier is part of the statement.  The equality holds at every point of $h^{-1}(W_1)$, and the
prime divisor `F` meets $h^{-1}(W_1)$ if and only if its generic point lies in it. -/
theorem lem_vanishing_discrepancies_local (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (W₁ : W.Opens) [IsNoetherian W₁.toScheme] [IsNoetherian (h ⁻¹ᵁ W₁).toScheme]
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    {Δ₁ : AlgebraicCycle W₁.toScheme ℚ} (hΔ₁ : ∀ x, Δ₁ x = Δ (W₁.ι x))
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ))
    {ω₁ : quasiCoherentDerivedCategory W₁.toScheme} (hω₁ : IsDualizingComplex ω₁.obj)
    (s₁ : RationalSection ω₁.obj) :
    ∃ (hh₁ : IsBirational (h ∣_ W₁)) (hK : IsRatCartier (logCanonicalDivisor hω₁ s₁ Δ₁)),
      ∀ y : (h ⁻¹ᵁ W₁).toScheme,
        discrepancy (h ∣_ W₁) hh₁ hω₁ s₁ hK y = discrepancy h hh hω s hΔ ((h ⁻¹ᵁ W₁).ι y) := by
  sorry

end Discrepancies

/-! ### Section 9: normalization in a finite algebra over the function field -/

section Normalization

open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

section

variable {W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W] [AlgebraicGeometry.IsIntegral W]
  {L : CommRingCat.{u}} (φ : W.functionField ⟶ L)

omit [AlgebraicGeometry.IsNoetherian W] in
/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz-finite`), the morphism `g` is finite and surjective.

Source statement: "Let $W$ be a normal integral excellent Noetherian scheme over $\mathbb{Q}$ with
function field $K$.  [...]  Fix a finite product $L$ of finite field extensions
$L_1, \ldots, L_e$ of $K$.  Denote by $g\colon V \to W$ the normalization of $W$ in $L$ [...].  The
morphism $g$ is finite and surjective."

In all the claims of Lemma 9.16 (1) the ring `L` is reduced and finite over the function field,
which is the same as a finite product of finite field extensions; here it is not zero, since
$e \geq 1$.  Normality of `W` and characteristic zero are not needed. -/
theorem lem_vanishing_hurwitz_finite [_root_.IsReduced L] (hφ : φ.hom.Finite) [Nontrivial L]
    (hW : IsQuasiExcellentScheme W) :
    IsFinite (fromNormalizationIn φ) ∧ Surjective (fromNormalizationIn φ) := by
  sorry

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz-finite`), the source of `g`.

Source statement: "Its source $V$ is normal, excellent, and Noetherian." -/
theorem lem_vanishing_hurwitz_finite_source [_root_.IsReduced L] (hφ : φ.hom.Finite)
    (hW : IsExcellentScheme W) :
    IsNormal (normalizationIn φ) ∧ IsExcellentScheme (normalizationIn φ) ∧
      AlgebraicGeometry.IsNoetherian (normalizationIn φ) := by
  sorry

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz-finite`), the dualizing complex.

Source statement: "Moreover, $g^!\omega^\bullet_W$ is a dualizing complex on $V$." -/
theorem lem_vanishing_hurwitz_finite_dualizing_complex [_root_.IsReduced L] (hφ : φ.hom.Finite)
    (hW : IsQuasiExcellentScheme W) :
    ∃ _ : AlgebraicGeometry.IsNoetherian (normalizationIn φ),
      ∀ ω : quasiCoherentDerivedCategory W, IsDualizingComplex ω.obj →
        IsDualizingComplex ((properShriek (fromNormalizationIn φ)).obj ω).obj := by
  sorry

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz-finite`), the components of `V`: there is exactly one
connected component `U` for each point `p` of $\operatorname{Spec}(L)$; it is an integral open
subscheme, it maps onto `W`, and it is the normalization of `W` in the local ring $L_p$.

Source statement: "The connected components of $V$ are the schemes $V_1, \ldots, V_e$.  For every
$i$, the scheme $V_i$ is integral with function field $L_i$, and it maps onto $W$."

If `L` is the product of the fields $L_1, \ldots, L_e$, then the local rings $L_p$ are the fields
$L_i$, and $V_i$ is the normalization of `W` in $L_i$. -/
theorem lem_vanishing_hurwitz_finite_components [_root_.IsReduced L] (hφ : φ.hom.Finite)
    (hW : IsQuasiExcellentScheme W) :
    Function.Bijective (fun p : Spec L ↦ (ConnectedComponents.mk (toNormalizationIn φ p) :
      _root_.ConnectedComponents (normalizationIn φ))) ∧
      ∀ p : Spec L, ∃ U : (normalizationIn φ).Opens,
        (U : Set (normalizationIn φ)) = _root_.connectedComponent (toNormalizationIn φ p) ∧
          AlgebraicGeometry.IsIntegral U ∧ fromNormalizationIn φ '' U = Set.univ ∧
            ∃ e : U.toScheme ≅ normalizationIn (φ ≫ StructureSheaf.toStalk L p),
              e.hom ≫ fromNormalizationIn _ = U.ι ≫ fromNormalizationIn φ := by
  sorry

omit [AlgebraicGeometry.IsNoetherian W] in
/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz-finite`), the function fields of the components.

Source statement: "For every $i$, the scheme $V_i$ is integral with function field $L_i$ [...]."

The image in `V` of the point `p` of $\operatorname{Spec}(L)$ is the generic point of the component
which belongs to `p`, and its local ring is $L_p$. -/
theorem lem_vanishing_hurwitz_finite_function_fields (hφ : φ.hom.Finite) (p : Spec L) :
    IsIso ((toNormalizationIn φ).stalkMap p) := by
  sorry

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz-finite`), finite covers.

Source statement: "Moreover, every finite surjective morphism from a normal integral scheme to $W$
is the normalization of $W$ in the function field of its source."

A surjective morphism is dominant. -/
theorem lem_vanishing_hurwitz_finite_covers {V : Scheme.{u}} [AlgebraicGeometry.IsIntegral V]
    [IsNormal V] (g : V ⟶ W) [IsFinite g] [IsDominant g] :
    ∃ e : V ≅ normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap g)),
      e.hom ≫ fromNormalizationIn _ = g := by
  sorry

end

section

variable {W V : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] [IsNormal V]
  [IsLocallyNoetherian V] (g : V ⟶ W) (hg : IsMaximallyDominating g)

include hg in
/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz-divisors`), images of prime divisors.

Source statement: "The image of every prime divisor $P^\prime$ of $V$ is a prime divisor
$g(P^\prime)$ of $W$."

In the claims of Lemma 9.16 (2) the morphism `g` is any finite morphism of normal schemes which maps
generic points to generic points, as the normalization of the print does.  A finite morphism is
closed, so the image is the closure of `g x`, for the generic point `x` of $P^\prime$. -/
theorem lem_vanishing_hurwitz_divisors [IsFinite g] (x : V) : coheight (g x) = coheight x := by
  sorry

include hg in
/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz-divisors`), prime divisors over a prime divisor.

Source statement: "For every prime divisor $P$ of $W$, the set of prime divisors $P^\prime$ of $V$
with $g(P^\prime) = P$ is finite, and it contains a prime divisor of every $V_i$."

Here `w` is the generic point of `P` and `η` that of $V_i$.  If `W` is integral, as in the print,
then `g` maps `η` to the generic point of `W`, which specializes to `w`. -/
theorem lem_vanishing_hurwitz_divisors_over [IsFinite g] {w : W} (hw : coheight w = 1) :
    {x : V | coheight x = 1 ∧ g x = w}.Finite ∧
      ∀ η ∈ genericPoints V, g η ⤳ w → ∃ x, coheight x = 1 ∧ η ⤳ x ∧ g x = w := by
  sorry

include hg in
/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz-divisors`), ramification indices are positive.

Source statement: "The ramification index of $g$ at $P^\prime$ is
$r_{P^\prime} := \operatorname{ord}_{P^\prime}(g^\ast\pi)$.  Then $r_{P^\prime} \geq 1$ [...]." -/
theorem lem_vanishing_hurwitz_divisors_positive {x : V} (hx : coheight x = 1)
    (hgx : coheight (g x) = 1) : 1 ≤ g.ramificationIndex x := by
  sorry

/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz-divisors`), orders of rational functions.

Source statement: "Given a prime divisor $P^\prime$ of $V$, let $\pi$ be a uniformizer of the local
ring of $W$ at the generic point of $g(P^\prime)$.  The ramification index of $g$ at $P^\prime$ is
$r_{P^\prime} := \operatorname{ord}_{P^\prime}(g^\ast\pi)$.  Then [...]
$\operatorname{ord}_{P^\prime}(g^\ast f) = r_{P^\prime}\operatorname{ord}_{g(P^\prime)}(f)$ for
every nonzero rational function $f$ on $W$."

The ramification index is that of the extension of local rings; the definition of the print is the
case $f = \pi$. -/
theorem lem_vanishing_hurwitz_divisors_orders {x : V} (hx : coheight x = 1)
    (hgx : coheight (g x) = 1) (f : W.GenericFunctions) :
    V.orderAt (g.genericPullback hg f) x = g.ramificationIndex x * W.orderAt f (g x) := by
  sorry

omit [IsNormal W] [IsLocallyNoetherian W] [IsNormal V] [IsLocallyNoetherian V] in
/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz-divisors`), the coefficients of the pullback of a
`ℚ`-divisor.

Source statement: "For a $\mathbb{Q}$-divisor $D$ on $W$, define $g^\ast D$ to be the
$\mathbb{Q}$-divisor on $V$ with coefficient $r_{P^\prime}\operatorname{coeff}_{g(P^\prime)}(D)$ at
$P^\prime$." -/
theorem lem_vanishing_hurwitz_divisors_coefficients [IsFinite g] (D : AlgebraicCycle W ℚ) (x : V) :
    finitePullback g D x = g.ramificationIndex x * D (g x) := by
  sorry

/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz-divisors`), the pullback of a `ℚ`-Cartier divisor.

Source statement: "If $D$ is $\mathbb{Q}$-Cartier, then $g^\ast D$ is the pullback of
Definition 9.2 (2), and it is $\mathbb{Q}$-Cartier." -/
theorem lem_vanishing_hurwitz_divisors_pullback [IsFinite g] {D : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) :
    ratCartierPullback g hg hD = finitePullback g D ∧ IsRatCartier (finitePullback g D) := by
  sorry

end

section

variable {W Y : Scheme.{u}}

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the scheme `Y`.

Source statement: "In Setup 9.15, let $h\colon Y \to W$ be a proper birational morphism with $Y$
normal.  Then $Y$ is integral and excellent, and $h$ identifies its function field with $K$." -/
theorem lem_vanishing_finite_models [AlgebraicGeometry.IsIntegral W] (hW : IsExcellentScheme W)
    [IsNormal Y] (h : Y ⟶ W) [LocallyOfFiniteType h] (hh : IsBirational h) :
    ∃ (_ : AlgebraicGeometry.IsIntegral Y) (_ : IsDominant h),
      Function.Bijective (dominantFunctionFieldMap h) ∧ IsExcellentScheme Y := by
  sorry

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the dualizing complex.

Source statement: "Moreover, $h^!\omega^\bullet_W$ is a dualizing complex on $Y$."

This holds for every proper morphism `h`; the scheme `Y` is then Noetherian. -/
theorem lem_vanishing_finite_models_dualizing_complex [AlgebraicGeometry.IsNoetherian W] (h : Y ⟶ W)
    [IsProper h] :
    ∃ _ : AlgebraicGeometry.IsNoetherian Y, ∀ ω : quasiCoherentDerivedCategory W,
      IsDualizingComplex ω.obj → IsDualizingComplex ((properShriek h).obj ω).obj := by
  sorry

variable [AlgebraicGeometry.IsIntegral W] [AlgebraicGeometry.IsIntegral Y] {L : CommRingCat.{u}}

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the morphism $h_L$.

Source statement: "For the normalization $g_Y\colon Y_L \to Y$ of $Y$ in $L$, there exists a unique
morphism $h_L\colon Y_L \to V$ with $g \circ h_L = h \circ g_Y$ which induces the identity of $L$ at
the generic points."

The algebra `L` over the function field of `Y` is one over that of `W` through `h`.  The morphism
`h` need only be dominant. -/
theorem lem_vanishing_finite_models_morphism (h : Y ⟶ W) [IsDominant h]
    (ψ : Y.functionField ⟶ L) :
    ∃! hL : normalizationIn ψ ⟶
        normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ),
      hL ≫ fromNormalizationIn _ = fromNormalizationIn ψ ≫ h ∧
        toNormalizationIn ψ ≫ hL = toNormalizationIn _ := by
  sorry

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the properties of $h_L$.

Source statement: "The morphism $h_L$ is proper and birational, and it is an isomorphism over
$|g|^{-1}(U_h)$."

The last claim says that the inverse image of $U_h$ is contained in the largest open subset over
which $h_L$ is an isomorphism.  By `lem_vanishing_finite_models`, a proper birational morphism `h`
with `Y` normal is dominant. -/
theorem lem_vanishing_finite_models_morphism_properties [AlgebraicGeometry.IsNoetherian W]
    [IsNormal W] (hW : IsQuasiExcellentScheme W) (h : Y ⟶ W) [IsProper h] [IsDominant h]
    (hh : IsBirational h) [_root_.IsReduced L] (ψ : Y.functionField ⟶ L) (hψ : ψ.hom.Finite)
    {hL : normalizationIn ψ ⟶ normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ)}
    (h₁ : hL ≫ fromNormalizationIn _ = fromNormalizationIn ψ ≫ h)
    (h₂ : toNormalizationIn ψ ≫ hL = toNormalizationIn _) :
    IsProper hL ∧ IsBirational hL ∧ fromNormalizationIn _ ⁻¹ᵁ h.isoOpen ≤ hL.isoOpen := by
  sorry

end

end Normalization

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
  sorry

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
  sorry

include hW hω in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the section
$\operatorname{Tr}_{L/K} \otimes s$: its components are nonzero, so it is a rational section of
$g^!\omega$, and it is the only one which corresponds to $l \mapsto \operatorname{Tr}_{L/K}(l)s$.

Source statement: "Finally, the canonical divisor $K_V$ associated with $g^!\omega^\bullet_W$ and
the components of $\operatorname{Tr}_{L/K} \otimes s$ satisfies […]." -/
theorem lem_vanishing_hurwitz_formula_section :
    ∃! s' : RationalSection ((properShriek g).obj ω).obj, IsFieldTraceSection g hg s s' := by
  sorry

include hW hω hg in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the canonical sheaf.

Source statement: "Then the cohomology sheaf $\omega_V := \mathcal{H}^m(g^!\omega^\bullet_W)$ is the
canonical sheaf of every $V_i$ in the sense of \Cref{def:pairs}\eqref{def:pairs-canonical}."

The integer of Definition 9.9 (1) for a component is the degree of any rational section at its
generic point; for `W` this is the degree `m` of `s`. -/
theorem lem_vanishing_hurwitz_formula_canonical_sheaf
    (s' : RationalSection ((properShriek g).obj ω).obj) (ζ : genericPoints V) :
    s'.degree ζ = s.degree η₀ := by
  sorry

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
  sorry

include hW hω hg in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz-formula`), the ramified prime divisors.

Source statement: "In particular, $r_{P^\prime} = 1$ for all but finitely many $P^\prime$."

The prime divisors are given by their generic points `x`. -/
theorem lem_vanishing_hurwitz_formula_finitely_many :
    {x : V | coheight x = 1 ∧ g.ramificationIndex x ≠ 1}.Finite := by
  sorry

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
  sorry

include hs' in
/-- **Proposition 9.18 (1)** (`prop:vanishing-finite-discrepancy`), the second claim: the
`ℚ`-divisor $K_V + \Delta_V$ is `ℚ`-Cartier.

Source statement: "The $\mathbb{Q}$-divisor $K_V + \Delta_V$ equals $g^\ast(K_W + \Delta_W)$, and it
is $\mathbb{Q}$-Cartier." -/
theorem prop_vanishing_finite_discrepancy_pullback_rat_cartier
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    IsRatCartier (logCanonicalDivisor (isDualizingComplex_properShriek g ω hω) s'
      (finiteBoundary hW g hg ⟨ω, hω⟩ Δ)) := by
  sorry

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
  sorry

end FiniteCovers

/-! ### Section 9: Kummer covers -/

section KummerCovers

open TensorProduct IsLocalRing

variable {B ι : Type u} [CommRing B] (a : ι → B) (w : ℕ)

/-- **Lemma 9.20 (1)** (`lem:vanishing-kummer-regular`), the module structure: the ring
$B_3 = B[t_i : i \in \iota]/(t_i^w - a_i)$ is finite and free over `B`.

Source statement: "Pick a unit $u$ of $B_1$, an integer $w \geq 1$, and elements $z_1, \ldots, z_c
\in B_1$ with $c \geq 0$. [...] Set $B_3 := B_1[T,s_1,\dots,s_c]/(T^w - u, s_1^w - z_1,\dots,s_c^w -
z_c)$ [...]. The ring $B_3$ is finite and free over $B_1$".

The unit $u$ and the elements $z_1, \dots, z_c$ are the members of the family `a`; a unit vanishes
at no point, so that $u$ is not treated separately, here and below. -/
theorem lem_vanishing_kummer_regular_free [Finite ι] [NeZero w] :
    Module.Free B (KummerAlgebra a w) ∧ Module.Finite B (KummerAlgebra a w) := by
  sorry

/-- **Lemma 9.20 (1)** (`lem:vanishing-kummer-regular`), regularity.

Source statement: "Suppose that, for every point $y^\prime \in Y_1$, those $z_j$ which vanish at
$y^\prime$ form part of a regular system of parameters of $\mathcal{O}_{Y_1,y^\prime}$. [...] $U$ is
regular."

The integer `w` is a unit of `B` since the print assumes $\mathbb{Q} \subseteq B$.  It is not needed
that `B` is a domain. -/
theorem lem_vanishing_kummer_regular [Finite ι] [NeZero w] [IsRegularRing B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B)) :
    IsRegularRing (KummerAlgebra a w) := by
  sorry

/-- **Lemma 9.20 (1) (a)** (`lem:vanishing-kummer-regular`).

Source statement: "the element $s_j$ vanishes at $u^\prime$ if, and only if, $z_j$ vanishes at
$y^\prime$". -/
theorem lem_vanishing_kummer_regular_vanishing [NeZero w] (q : Ideal (KummerAlgebra a w))
    [q.IsPrime] (i : ι) :
    KummerAlgebra.root a w i ∈ q ↔ a i ∈ q.comap (algebraMap B _) := by
  sorry

/-- **Lemma 9.20 (1) (b)** (`lem:vanishing-kummer-regular`).

Source statement: "those $s_j$ which vanish at $u^\prime$ form part of a regular system of
parameters of $\mathcal{O}_{U,u^\prime}$". -/
theorem lem_vanishing_kummer_regular_parameters [Finite ι] [NeZero w] [IsRegularRing B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B))
    (q : Ideal (KummerAlgebra a w)) [q.IsPrime] :
    IsPartOfRegularParametersAt (KummerAlgebra.root a w) q := by
  sorry

/-- **Lemma 9.20 (1) (c)** (`lem:vanishing-kummer-regular`).

Source statement: "if no $z_j$ vanishes at $y^\prime$, then a regular system of parameters of
$\mathcal{O}_{Y_1,y^\prime}$ is a regular system of parameters of $\mathcal{O}_{U,u^\prime}$."

A regular system of parameters is AxiomMath's `IsLocalRing.IsRegularSystemOfParameters`. -/
theorem lem_vanishing_kummer_regular_parameters_of_base [Finite ι] [NeZero w] [IsNoetherianRing B]
    (p : Ideal B) [p.IsPrime] (q : Ideal (KummerAlgebra a w)) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower B (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsRegularLocalRing (Localization.AtPrime p)] (hw : IsUnit (w : B)) (hp : ∀ i, a i ∉ p) {n : ℕ}
    {y : Fin n → maximalIdeal (Localization.AtPrime p)} (hy : IsRegularSystemOfParameters y)
    {y' : Fin n → maximalIdeal (Localization.AtPrime q)}
    (h : ∀ i, (y' i : Localization.AtPrime q) =
      algebraMap (Localization.AtPrime p) (Localization.AtPrime q) (y i)) :
    IsRegularSystemOfParameters y' := by
  sorry

/-- **Lemma 9.20 (1)** (`lem:vanishing-kummer-regular`), the zero locus of the roots.

Source statement: "Finally, the reduced closed subscheme of $U$ with support the zero locus of
$s_1 \cdots s_c$ is empty or a strict normal crossings divisor."

The root of the unit $u$ is one more factor of the product here; it is a unit, so that the zero
locus is that of the print.  The condition on a closed subset includes that it is empty. -/
theorem lem_vanishing_kummer_regular_normal_crossings [Fintype ι] [NeZero w] [IsRegularRing B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B)) :
    HasStrictNormalCrossingsSupport (Y := Spec (.of (KummerAlgebra a w)))
      ⟨PrimeSpectrum.zeroLocus {∏ i, KummerAlgebra.root a w i},
        PrimeSpectrum.isClosed_zeroLocus _⟩ := by
  sorry

/-- **Lemma 9.20 (2)** (`lem:vanishing-kummer-normalization`): the ring $L' = B_3 \otimes_B K$ is a
finite product of finite field extensions of the fraction field `K`, and $B_3$ is the integral
closure of `B` in it.

Source statement: "The ring $L^\prime := B_3 \otimes_{B_1} K$ is a finite product of finite field
extensions of $K$. Moreover, $U$ is the normalization of $Y_1$ in $L^\prime$."

A finite `K`-algebra is a finite product of finite field extensions if and only if it is reduced
(Mathlib's `IsArtinianRing.equivPi`).  The normalization of $\operatorname{Spec}(B)$ in an algebra
is the spectrum of the integral closure of `B`. -/
theorem lem_vanishing_kummer_normalization [Finite ι] [NeZero w] [IsRegularRing B] [IsDomain B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B))
    (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K] :
    letI : Algebra (KummerAlgebra a w) (K ⊗[B] KummerAlgebra a w) :=
      Algebra.TensorProduct.rightAlgebra
    IsReduced (K ⊗[B] KummerAlgebra a w) ∧ Module.Finite K (K ⊗[B] KummerAlgebra a w) ∧
      IsIntegralClosure (KummerAlgebra a w) B (K ⊗[B] KummerAlgebra a w) := by
  sorry

variable [Finite ι] [NeZero w]

/-- **Lemma 9.20 (3)** (`lem:vanishing-kummer-ramification`), images of prime divisors.

Source statement: "Let $P^\prime$ be a prime divisor of $U$.  Then its image $P$ is a prime divisor
of $Y_1$."

A finite morphism is closed, so that the image is the closure of the image of the generic point;
every point has the codimension of its image. -/
theorem lem_vanishing_kummer_ramification_images (x : Spec (.of (KummerAlgebra a w))) :
    coheight (kummerCover a w x) = coheight x := by
  sorry

variable [IsRegularRing B]
  (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B))

include ha hw

/-- **Lemma 9.20 (3)** (`lem:vanishing-kummer-ramification`), the ramification index over the zero
loci.

Source statement: "If $P$ is contained in the zero locus of some $z_j$, then the ramification index
of $U \to Y_1$ at $P^\prime$ is $w$." -/
theorem lem_vanishing_kummer_ramification {x : Spec (.of (KummerAlgebra a w))}
    (hx : coheight x = 1) {i : ι} (hi : a i ∈ (kummerCover a w x).asIdeal) :
    (kummerCover a w).ramificationIndex x = w := by
  sorry

/-- **Lemma 9.20 (3)** (`lem:vanishing-kummer-ramification`), the ramification index elsewhere.

Source statement: "Otherwise, it is $1$." -/
theorem lem_vanishing_kummer_ramification_unramified {x : Spec (.of (KummerAlgebra a w))}
    (hx : coheight x = 1) (hi : ∀ i, a i ∉ (kummerCover a w x).asIdeal) :
    (kummerCover a w).ramificationIndex x = 1 := by
  sorry

end KummerCovers

/-! ### Section 9: charts of cyclic covers -/

section CyclicChart

open CategoryTheory Limits TopologicalSpace Order AlgebraicGeometry AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}} [IsIntegral Y] {w : ℕ} [NeZero w]

/-- **Lemma 9.37 (1)** (`lem:vanishing-quotient-rational-chart`).

Source statement: "For every $y \in Y$, there exist an integral affine open neighborhood
$Y_1 = \operatorname{Spec}(B_1)$ of $y$, elements $z_1,\dots,z_c \in B_1$, and a unit $u$ of $B_1$
with the following properties: the elements $z_1,\dots,z_c$ are as in Lemma 9.20, and the zero loci
of these elements are the intersections with $Y_1$ of the components of $D$ meeting $Y_1$; the
morphism $g\colon U \to Y_1$ of Lemma 9.20 defined by $z_1,\dots,z_c$, $u$, and $w$ is the composite
of a finite surjective morphism $\upsilon\colon U \to \overline{V} \times_Y Y_1$ with the projection
$\overline{V} \times_Y Y_1 \to Y_1$."

The components of `D` are the closures of the points of `T`, and `Z` is the support of `D`.  The
condition on $\operatorname{div}(z)$ is that `Z` contains the points of codimension one at which `z`
has nonzero order.  The family of the $z_j$ is indexed by the generic points of the components which
meet $Y_1$.  Instead of a scheme over $\mathbb{Q}$ it suffices that `w` is a unit on `Y`, and `Y`
need not be excellent. -/
theorem lem_vanishing_quotient_rational_chart [AlgebraicGeometry.IsNoetherian Y] (hY : IsRegular Y)
    (hw : IsUnit (w : Γ(Y, ⊤))) {ζ : Γ(Y, ⊤)} (hζ : IsPrimitiveRoot ζ w) {T : Set Y}
    (hT : ∀ t ∈ T, coheight t = 1) {Z : Closeds Y} (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (hD : HasStrictNormalCrossingsSupport Z) {z : Γ(Y, ⊤)} (hz : z ≠ 0)
    (hzZ : ∀ x, coheight x = 1 → Y.ord (Y.germToFunctionField ⊤ z) x ≠ 0 → x ∈ Z) (y : Y) :
    ∃ Y₁ : Y.affineOpens, y ∈ Y₁.1 ∧ ∃ (a : {t : Y // t ∈ T ∧ t ∈ Y₁.1} → Γ(Y, Y₁))
      (u : Γ(Y, Y₁)ˣ),
      (∀ (p : Ideal Γ(Y, Y₁)) [p.IsPrime],
        IsPartOfRegularParametersAt (Option.elim · (u : Γ(Y, Y₁)) a) p) ∧
      (∀ t, (Y₁.1 : Set Y) \ Y.basicOpen (a t) = closure {t.1} ∩ Y₁.1) ∧
      ∃ υ : Spec (.of (KummerAlgebra (Option.elim · (u : Γ(Y, Y₁)) a) w)) ⟶
          pullback (fromNormalizationIn (CommRingCat.ofHom
            (AdjoinRoot.of (Polynomial.X ^ w -
              Polynomial.C (Y.germToFunctionField ⊤ z))))) Y₁.1.ι,
        IsFinite υ ∧ Surjective υ ∧ υ ≫ pullback.snd _ _ =
          kummerCover (Option.elim · (u : Γ(Y, Y₁)) a) w ≫ Y₁.2.isoSpec.inv := by
  sorry

end CyclicChart

/-! ### Section 9: regular morphisms and divisors -/

section RegularPullback

open Scheme.IdealSheafData (vanishingIdeal)

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

/-- **Reminder 9.26** (`remind:vanishing-regular`), the dimension formula.

Source statement: "Let $p\colon Y^\prime \to Y$ be a regular morphism of Noetherian schemes and
$y^\prime$ a point of $Y^\prime$.  Set $y := p(y^\prime)$.  [...]  we have
$\dim\mathcal{O}_{Y^\prime,y^\prime} = \dim\mathcal{O}_{Y,y} +
\dim(\mathcal{O}_{Y^\prime,y^\prime}/\mathfrak{m}_y\mathcal{O}_{Y^\prime,y^\prime})$."

The scheme $Y'$ of the print is `X`, here and in the statements below.  The formula holds for a flat
morphism of locally Noetherian schemes; a regular morphism is flat by definition. -/
theorem remind_vanishing_regular [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Flat p] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (p x)) +
      ringKrullDim (X.presheaf.stalk x ⧸
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom) := by
  sorry

/-- **Reminder 9.26** (`remind:vanishing-regular`), the local rings of the fibres.

Source statement: "The ring $\mathcal{O}_{Y^\prime,y^\prime}/\mathfrak{m}_y
\mathcal{O}_{Y^\prime,y^\prime}$ is regular because it is a local ring of the fiber of $p$ over
$y$." -/
theorem remind_vanishing_regular_fibres (hp : p.IsRegular) (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom) := by
  sorry

/-- **Reminder 9.26** (`remind:vanishing-regular`), ascent of regularity.

Source statement: "If $Y$ is regular, then so is $Y^\prime$." -/
theorem remind_vanishing_regular_ascent [IsLocallyNoetherian X] (hp : p.IsRegular)
    (hY : AlgebraicGeometry.IsRegular Y) : AlgebraicGeometry.IsRegular X := by
  sorry

/-- **Reminder 9.26** (`remind:vanishing-regular`), base change.

Source statement: "The base change of $p$ by a morphism locally of finite type is regular."

Only the source of `p` has to be locally Noetherian. -/
theorem remind_vanishing_regular_base_change {X' Y' : Scheme.{u}} {q : X' ⟶ Y'} {g' : X' ⟶ X}
    {g : Y' ⟶ Y} [IsLocallyNoetherian X] [LocallyOfFiniteType g] (h : IsPullback g' q p g)
    (hp : p.IsRegular) : q.IsRegular := by
  sorry

section NormalCrossings

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y] {T : Set Y} {Z : Closeds Y}

/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), the preimages of the components.

Source statement: "Let $p\colon Y^\prime \to Y$ be a regular morphism of Noetherian schemes with $Y$
regular.  Consider a strict normal crossings divisor $D = \sum_i D_i$ on $Y$ with components $D_i$
[...].  Then every $D_i \times_Y Y^\prime$ is a disjoint union of prime divisors of $Y^\prime$
[...]."

The divisor `D` is the reduced subscheme on the closed subset `Z`, and its components are the
closures of the points `t` of the set `T`.  For `t ∈ T` the subscheme $D_t \times_Y Y^\prime$ is the
reduced subscheme on the preimage of the closure of `t`, and this preimage is the disjoint union of
the closures of the points of codimension one over `t`.  The regularity of `Y` at the points of `D`
is part of the definition of strict normal crossings. -/
theorem lem_vanishing_snc_base_change (hp : p.IsRegular) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) (h : HasStrictNormalCrossingsSupport Z) {t : Y}
    (ht : t ∈ T) :
    (vanishingIdeal ⟨closure {t}, isClosed_closure⟩).comap p =
        vanishingIdeal ⟨p ⁻¹' closure {t}, isClosed_closure.preimage p.continuous⟩ ∧
      p ⁻¹' closure {t} = ⋃ t' ∈ {t' : X | coheight t' = 1 ∧ p t' = t}, closure {t'} ∧
      {t' : X | coheight t' = 1 ∧ p t' = t}.PairwiseDisjoint fun t' ↦ closure {t'} := by
  sorry

/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), the indices.

Source statement: "[...] and no prime divisor occurs for two indices." -/
theorem lem_vanishing_snc_base_change_indices (hp : p.IsRegular) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) (h : HasStrictNormalCrossingsSupport Z) {t₁ t₂ : Y}
    (h₁ : t₁ ∈ T) (h₂ : t₂ ∈ T) {t' : X} (ht' : coheight t' = 1) (h₁' : p t' ∈ closure {t₁})
    (h₂' : p t' ∈ closure {t₂}) : t₁ = t₂ := by
  sorry

/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), the sum.

Source statement: "The sum $D \times_Y Y^\prime$ of all these prime divisors is a strict normal
crossings divisor."

The sum is the reduced subscheme on the preimage of the support `Z` of `D`. -/
theorem lem_vanishing_snc_base_change_sum (hp : p.IsRegular)
    (h : HasStrictNormalCrossingsSupport Z) :
    HasStrictNormalCrossingsSupport (Z.preimage p.continuous) := by
  sorry

end NormalCrossings

section

variable [IsNormal X] [IsNormal Y] [IsLocallyNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

open scoped Classical in
/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), the pullback of a divisor.

Source statement: "Consider [...] a $\mathbb{Q}$-divisor $B = \sum_i b_iD_i$.  [...]  Moreover,
$p^\ast B = \sum_i b_i(D_i \times_Y Y^\prime)$."

The divisors $D_i$ are the closures of the points of the set `T`.  By
`lem_vanishing_snc_base_change` the prime divisors of $D_i \times_Y Y^\prime$ are given by the
points of codimension one over the point of `T` which belongs to $D_i$; there the coefficient of the
pullback is $b_i$, and at all other points it is zero.  That `B` is `ℚ`-Cartier and that `p` maps
generic points to generic points, which the pullback needs, is part of the statement.  The scheme
$Y^\prime$ is regular by `remind_vanishing_regular_ascent`, and regular schemes are normal, so that
normality is no further assumption. -/
theorem lem_vanishing_snc_base_change_pullback (hp : p.IsRegular)
    (hY : AlgebraicGeometry.IsRegular Y) {B : AlgebraicCycle Y ℚ} (hB : B.IsWeilDivisor) {T : Set Y}
    (hBT : B.support ⊆ T) :
    ∃ (hh : IsMaximallyDominating p) (hC : IsRatCartier B), ∀ x : X,
      ratCartierPullback p hh hC x = if coheight x = 1 ∧ p x ∈ T then B (p x) else 0 := by
  sorry

/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), rounding.

Source statement: "In particular, $\lceil p^\ast B \rceil = p^\ast\lceil B \rceil$."

The conditions under which the two pullbacks are formed are part of the statement, as in
`lem_vanishing_snc_base_change_pullback`. -/
theorem lem_vanishing_snc_base_change_rounding (hp : p.IsRegular)
    (hY : AlgebraicGeometry.IsRegular Y) {B : AlgebraicCycle Y ℚ} (hB : B.IsWeilDivisor) :
    ∃ (hh : IsMaximallyDominating p) (hC : IsRatCartier B) (hC' : IsRatCartier B.roundUp.toRat),
      (ratCartierPullback p hh hC).roundUp.toRat = ratCartierPullback p hh hC' := by
  sorry

end

section TwoCases

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the two cases.

Source statement: "Let $p\colon W^\prime \to W$ be a regular morphism of normal Noetherian schemes.
Consider a prime divisor $P^\prime$ of $W^\prime$ with generic point $\xi^\prime$.  Set
$\xi := p(\xi^\prime)$.  [...]  one of the following two cases
occurs: The point $\xi$ is the generic point of a prime divisor $P$, and
$\mathcal{O}_{W^\prime,\xi^\prime}/\mathfrak{m}_\xi\mathcal{O}_{W^\prime,\xi^\prime}$ is a field.
[...]  The point $\xi$ is a generic point of $W$."

That the quotient is a field is stated as the equality of $\mathfrak{m}_\xi
\mathcal{O}_{W^\prime,\xi^\prime}$ with the maximal ideal. -/
theorem rem_vanishing_regular_pullback_cases (hp : p.IsRegular) {x : X} (h : coheight x = 1) :
    (coheight (p x) = 1 ∧
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom =
        IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∨ coheight (p x) = 0 := by
  sorry

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the first case.

Source statement: "Then a uniformizer of $\mathcal{O}_{W,\xi}$ is a uniformizer of
$\mathcal{O}_{W^\prime,\xi^\prime}$." -/
theorem rem_vanishing_regular_pullback_uniformizer [IsNormal X] [IsNormal Y] (hp : p.IsRegular)
    {x : X} (h : coheight x = 1) (h' : coheight (p x) = 1) {ϖ : Y.presheaf.stalk (p x)}
    (hϖ : Irreducible ϖ) : Irreducible ((p.stalkMap x).hom ϖ) := by
  sorry

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] in
/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the second case.

Source statement: "The point $\xi$ is a generic point of $W$.  Then every nonzero element of the
field $\mathcal{O}_{W,\xi}$ pulls back to a unit of $\mathcal{O}_{W^\prime,\xi^\prime}$."

It holds for every morphism to a reduced scheme. -/
theorem rem_vanishing_regular_pullback_units [AlgebraicGeometry.IsReduced Y] (x : X)
    (h : coheight (p x) = 0) {a : Y.presheaf.stalk (p x)} (ha : a ≠ 0) :
    IsUnit ((p.stalkMap x).hom a) := by
  sorry

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] in
/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), generic points.

Source statement: "Since $p$ is flat, it maps generic points of $W^\prime$ to generic points of
$W$." -/
theorem rem_vanishing_regular_pullback_generic_points (hp : p.IsRegular) :
    Set.MapsTo p (genericPoints X) (genericPoints Y) := by
  sorry

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the two pullbacks agree.

Source statement: "Hence, for a $\mathbb{Q}$-Cartier divisor $D$ on $W$, the divisor $p^\ast D$ of
\Cref{def:vanishing-regular-pullback} is the pullback of
\Cref{def:vanishing-divisors}\eqref{def:vanishing-divisors-cartier}."

That `p` maps generic points to generic points, which the second pullback needs, is part of the
statement. -/
theorem rem_vanishing_regular_pullback [IsNormal X] [IsNormal Y] (hp : p.IsRegular)
    {D : AlgebraicCycle Y ℚ} (hD : IsRatCartier D) :
    ∃ hh : IsMaximallyDominating p, ratCartierPullback p hh hD = D.regularPullback hp := by
  sorry

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), finiteness.

Source statement: "Next, let $D$ be a $\mathbb{Q}$-divisor on $W$.  [...]  Thus, only finitely many
coefficients of $p^\ast D$ are nonzero."

The scheme $W^\prime$ is quasi-compact, since it is Noetherian in the print. -/
theorem rem_vanishing_regular_pullback_finiteness [CompactSpace X] (hp : p.IsRegular)
    (D : AlgebraicCycle Y ℚ) : (D.regularPullback hp).support.Finite := by
  sorry

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the converse.

Source statement: "Conversely, let $P$ be a prime divisor of $W$ with generic point $\xi$ such that
the fiber of $p$ over $\xi$ is nonempty.  Pick a generic point $\xi^\prime$ of an irreducible
component of this fiber.  [...]  Hence, the closure of $\xi^\prime$ is a prime divisor of
$W^\prime$, and the first case occurs for it."

Flatness is enough. -/
theorem rem_vanishing_regular_pullback_converse [Flat p] {y : Y} (hy : coheight y = 1)
    {z : p.fiber y} (hz : z ∈ genericPoints (p.fiber y)) : coheight (p.fiberι y z) = 1 := by
  sorry

end TwoCases

section DivisorialModules

variable [AlgebraicGeometry.IsIntegral X] [IsNormal X] [IsLocallyNoetherian X] [IsAffine X]

/-- **Lemma 9.30 (1)** (`lem:vanishing-divisorial-base-change-finite`).

Source statement: "Let $S$ be a normal Noetherian domain with fraction field $L$ and $D$ a Weil
divisor on $\operatorname{Spec}(S)$.  [...]  The $S$-module
$\Gamma(\operatorname{Spec}(S),\mathcal{O}_{\operatorname{Spec}(S)}(D))$ is nonzero and finite."

Here and in the next two statements an affine scheme `X` stands for $\operatorname{Spec}(S)$.  The
module of sections is the submodule `divisorFunctions D ⊤` of the function field. -/
theorem lem_vanishing_divisorial_base_change_finite (D : AlgebraicCycle X ℤ) :
    divisorFunctions D (⊤ : X.Opens) ≠ ⊥ ∧ (divisorFunctions D (⊤ : X.Opens)).FG := by
  sorry

/-- **Lemma 9.30 (2)** (`lem:vanishing-divisorial-base-change-stalk`).

Source statement: "Let $P$ be a prime divisor of $\operatorname{Spec}(S)$ with generic point $\xi$.
Then the $\mathcal{O}_{\operatorname{Spec}(S),\xi}$-submodule of $L$ generated by
$\Gamma(\operatorname{Spec}(S),\mathcal{O}_{\operatorname{Spec}(S)}(D))$ consists of zero and the
nonzero $f \in L$ with $\operatorname{ord}_P(f) \geq -\operatorname{coeff}_P(D)$." -/
theorem lem_vanishing_divisorial_base_change_stalk (D : AlgebraicCycle X ℤ) {x : X}
    (hx : coheight x = 1) {f : X.functionField} :
    f ∈ Submodule.span (X.presheaf.stalk x)
        (divisorFunctions D (⊤ : X.Opens) : Set X.functionField) ↔ f = 0 ∨ -D x ≤ X.ord f x := by
  sorry

/-- **Lemma 9.30 (3)** (`lem:vanishing-divisorial-base-change-regular`).

Source statement: "Let $S \to S^\prime$ be a regular homomorphism to a normal Noetherian domain with
fraction field $L^\prime$.  Denote by
$p\colon \operatorname{Spec}(S^\prime) \to \operatorname{Spec}(S)$ the corresponding morphism.  Then
the $S^\prime$-submodule of $L^\prime$ generated by
$\Gamma(\operatorname{Spec}(S),\mathcal{O}_{\operatorname{Spec}(S)}(D))$ is
$\Gamma(\operatorname{Spec}(S^\prime),\mathcal{O}_{\operatorname{Spec}(S^\prime)}(p^\ast D))$."

The affine scheme $X'$ stands for $\operatorname{Spec}(S^\prime)$.  That `q` maps generic points to
generic points is no further assumption, by `rem_vanishing_regular_pullback_generic_points`. -/
theorem lem_vanishing_divisorial_base_change_regular {X' : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X'] [IsNormal X'] [IsLocallyNoetherian X'] [IsAffine X']
    {q : X' ⟶ X} [IsMaximallyDominating q] (hq : q.IsRegular) (D : AlgebraicCycle X ℤ) :
    Submodule.span Γ(X', ⊤) (functionFieldMap q '' divisorFunctions D (⊤ : X.Opens)) =
      divisorFunctions (D.regularPullback hq) (⊤ : X'.Opens) := by
  sorry

end DivisorialModules

end RegularPullback

/-! ### Section 9: regular base change -/

section RegularBaseChange

open CategoryTheory.Limits DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- **Lemma 9.31 (1)** (`lem:vanishing-canonical-base-change-base`), normality.

Source statement: "Let $W$ be a normal excellent Noetherian scheme over $\mathbb{Q}$ with a
dualizing complex $\omega^\bullet_W$.  Consider a regular morphism $p\colon W^\prime \to W$ with
$W^\prime$ Noetherian and excellent.  [...]  The scheme $W^\prime$ is normal."

Both schemes only have to be locally Noetherian, here and in the next statement. -/
theorem lem_vanishing_canonical_base_change_base_normal {W W' : Scheme.{u}} [IsLocallyNoetherian W']
    [IsLocallyNoetherian W] [IsNormal W] {p : W' ⟶ W} (hp : p.IsRegular) : IsNormal W' := by
  sorry

/-- **Lemma 9.31 (1)** (`lem:vanishing-canonical-base-change-base`), the canonical divisor.

Source statement: "Suppose that $\mathbf{L}p^\ast\omega^\bullet_W$ is a dualizing complex on
$W^\prime$.  [...]  Moreover, the canonical divisor $K_{W^\prime}$ associated with
$\mathbf{L}p^\ast\omega^\bullet_W$ and the pullback of the rational sections defining $K_W$ is
$p^\ast K_W$."

That $W'$ is normal is no further assumption, by the statement before; a regular morphism is flat by
definition.  The pullback of divisors is that of Definition 9.28. -/
theorem lem_vanishing_canonical_base_change_base {W W' : Scheme.{u}} [IsNormal W]
    [IsLocallyNoetherian W] [IsNormal W'] [IsLocallyNoetherian W'] {p : W' ⟶ W} [Flat p]
    (hp : p.IsRegular) {ω : quasiCoherentDerivedCategory W} (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) (s : RationalSection ω.obj) :
    (s.pullback p).divisor hω' = (s.divisor hω).regularPullback hp := by
  sorry

variable {W W' Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian W'] {p : W' ⟶ W} {p' : Y' ⟶ Y}
  {h' : Y' ⟶ W'} {h : Y ⟶ W}

/-- **Lemma 9.31 (2)** (`lem:vanishing-canonical-base-change-model`), the base change of a
resolution.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism with $Y$ regular.  Denote
by $p^\prime\colon Y \times_W W^\prime \to Y$ and
$h^\prime\colon Y \times_W W^\prime \to W^\prime$ the projections.  Then $Y \times_W W^\prime$ is
regular, and $h^\prime$ is proper and birational."

The fibre product $Y'$ is given by a cartesian square. -/
theorem lem_vanishing_canonical_base_change_model_regular [IsProper h] (hp : p.IsRegular)
    (sq : IsPullback p' h' h p) (hh : IsBirational h) (hY : AlgebraicGeometry.IsRegular Y) :
    AlgebraicGeometry.IsRegular Y' ∧ IsProper h' ∧ IsBirational h' := by
  sorry

/-- **Lemma 9.32** (`lem:vanishing-klt-base-change`), normality.

Source statement: "Let $W$ be a normal excellent Noetherian scheme over $\mathbb{Q}$ with a
dualizing complex $\omega^\bullet_W$ and $(W,\Delta)$ a klt pair.  Consider a regular morphism
$p\colon W^\prime \to W$ with $W^\prime$ Noetherian and excellent.  [...]  Then $W^\prime$ is
normal." -/
theorem lem_vanishing_klt_base_change_normal [IsNormal W] (hp : p.IsRegular) : IsNormal W' := by
  sorry

variable [IsNormal W] [IsNormal W'] {ω : quasiCoherentDerivedCategory W}

/-- **Lemma 9.31 (2)** (`lem:vanishing-canonical-base-change-model`), the canonical divisor.

Source statement: "Moreover, the canonical divisor $K_{Y \times_W W^\prime}$ defined through
$h^\prime$ by $\mathbf{L}p^\ast\omega^\bullet_W$ and the rational sections defining $K_{W^\prime}$
is $(p^\prime)^\ast K_Y$."

The scheme `Y` only has to be normal, which regular schemes are.  That $h'$ is proper and birational
is no further assumption, by the statement before; that $p'$ is regular is part of the statement. -/
theorem lem_vanishing_canonical_base_change_model [IsNoetherian Y] [IsNoetherian Y'] [IsNormal Y]
    [IsNormal Y'] [Flat p] [IsProper h] [IsProper h'] (hp : p.IsRegular)
    (sq : IsPullback p' h' h p) (hh : IsBirational h) (hh' : IsBirational h')
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) :
    ∃ hp' : p'.IsRegular, canonicalDivisor h' hh' hω' (s.pullback p) =
      (canonicalDivisor h hh hω s).regularPullback hp' := by
  sorry

/-- **Lemma 9.32** (`lem:vanishing-klt-base-change`), the canonical divisor.

Source statement: "Suppose that $\mathbf{L}p^\ast\omega^\bullet_W$ is a dualizing complex on
$W^\prime$.  [...]  The canonical divisor $K_{W^\prime}$ associated with
$\mathbf{L}p^\ast\omega^\bullet_W$ and the pullback of the rational sections defining $K_W$
satisfies $K_{W^\prime} + p^\ast\Delta = p^\ast(K_W + \Delta)$."

It holds for every `ℚ`-divisor $\Delta$, and that $W'$ is normal is no further assumption, by
`lem_vanishing_klt_base_change_normal`. -/
theorem lem_vanishing_klt_base_change_canonical_divisor [Flat p] (hp : p.IsRegular)
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) (Δ : AlgebraicCycle W ℚ) :
    logCanonicalDivisor hω' (s.pullback p) (Δ.regularPullback hp) =
      (logCanonicalDivisor hω s Δ).regularPullback hp := by
  sorry

end RegularBaseChange

/-! ### Section 9: regular homomorphisms of local rings -/

section RegularHomomorphisms

open IsLocalRing CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

/-- **Lemma 9.33 (1)** (`lem:regular-klt-base-change`): the base change of a dualizing complex along
a regular local homomorphism is a dualizing complex.

Source statement: "Let $(S,\mathfrak{m},k)$ be an excellent local $\mathbb{Q}$-algebra with a
dualizing complex $\omega^\bullet_S$. [...] Let $S \to S^\prime$ be a regular local homomorphism to
an excellent Noetherian local ring.  Then $\omega^\bullet_S \otimes^{\mathbf{L}}_S S^\prime$ is a
dualizing complex for $S^\prime$."

It holds for all Noetherian local rings: it is not needed that the two rings are excellent or
contain $\mathbb{Q}$. -/
theorem lem_regular_klt_base_change {S S' : Type u} [CommRing S] [CommRing S'] [IsLocalRing S]
    [IsLocalRing S'] [IsNoetherianRing S] [IsNoetherianRing S'] {f : S →+* S'} [IsLocalHom f]
    (hf : IsRegularRingHom f) {ω : DerivedCategory (ModuleCat.{u} S)}
    (hω : Dualizing.IsDualizingComplex ω) :
    Dualizing.IsDualizingComplex
      ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj ω) := by
  sorry

/-- **Lemma 9.33 (2)** (`lem:regular-klt-pair`), normality.

Source statement: "Suppose that $S$ is normal [...].  Let $S \to S^\prime$ be [a regular local
homomorphism to an excellent Noetherian local ring].  [...]  Then $S^\prime$ is normal".

The rings only have to be Noetherian, and the homomorphism need not be local. -/
theorem lem_regular_klt_pair_normal {S S' : CommRingCat.{u}} [IsNoetherianRing S]
    [IsNoetherianRing S'] [IsNormal (Spec S)] (φ : S ⟶ S') (hφ : IsRegularRingHom φ.hom) :
    IsNormal (Spec S') := by
  sorry

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

/-- **Lemma 9.33 (3)** (`lem:regular-klt-cases`), the completion: for a Noetherian local G-ring `S`,
the homomorphism $S \to \widehat{S}$ is a regular local homomorphism to an excellent local ring.

Source statement: "Let $(S,\mathfrak{m},k)$ be an excellent local $\mathbb{Q}$-algebra with a
dualizing complex $\omega^\bullet_S$. [...] The homomorphisms $S \to \widehat{S}$ and [...] are
regular local homomorphisms to excellent Noetherian local rings".

An excellent ring is a G-ring by definition, and it is Noetherian.  Neither a dualizing complex nor
$\mathbb{Q} \subseteq S$ is needed. -/
theorem lem_regular_klt_cases_completion (hS : IsGRing S) :
    IsRegularRingHom (algebraMap S (AdicCompletion (maximalIdeal S) S)) ∧
      IsLocalHom (algebraMap S (AdicCompletion (maximalIdeal S) S)) ∧
      IsExcellent (AdicCompletion (maximalIdeal S) S) := by
  sorry

/-- **Lemma 9.33 (3)** (`lem:regular-klt-cases`), the completion of the strict henselization: let
`S` be a Noetherian local G-ring and `A` a strict henselization of its completion $\widehat{S}$.
Then the homomorphism $S \to \widehat{A}$ is a regular local homomorphism to an excellent local
ring.

Source statement: "The homomorphisms [...] and $S \to \widehat{(\widehat{S})^{\textrm{sh}}}$ are
regular local homomorphisms to excellent Noetherian local rings".

An excellent ring is a G-ring by definition, and it is Noetherian.  A strict henselization is
AxiomMath's `IsLocalRing.IsHenselization` for a separable closure `K` of the residue field. -/
theorem lem_regular_klt_cases_strict_henselization (hS : IsGRing S) {A : Type u}
    [CommRing A] [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal S) S) A] (K : Type u)
    [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal S) S)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal S) S)) K]
    [IsHenselization (AdicCompletion (maximalIdeal S) S) K A] :
    let f := ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
      (algebraMap (AdicCompletion (maximalIdeal S) S) A)).comp
        (algebraMap S (AdicCompletion (maximalIdeal S) S))
    ∃ _ : IsLocalRing (AdicCompletion (maximalIdeal A) A), IsRegularRingHom f ∧ IsLocalHom f ∧
      IsExcellent (AdicCompletion (maximalIdeal A) A) := by
  sorry

end RegularHomomorphisms

/-! ### Section 9: invariants of cyclic covers -/

section CyclicCovers

section

variable {K : Type u} [Field K] {w : ℕ} {x : K} (hw : w ≠ 0) (hx : x ≠ 0) (B : Type u) [CommRing B]
  [Algebra B K] (a : ℤ)

/-- **Lemma 9.36** (`lem:vanishing-invariants`), stability: the submodule $t^a C$ of
$L = K[t]/(t^w - x)$, for the integral closure `C` of `B` in `L`, is stable under the
automorphisms $\sigma_\theta$ with $\sigma_\theta(t) = \theta t$ of Setup 9.35.

Source statement: "Then, for every integer $a$, the $B$-submodule $t^aC$ of $L$ is stable under
$\mu_w$".

It holds for every ring `B` with a homomorphism to `K`. -/
theorem lem_vanishing_invariants_stable (θ : rootsOfUnity w K)
    {f : AdjoinRoot (Polynomial.X ^ w - Polynomial.C x)}
    (hf : f ∈ AdjoinRoot.cyclicModule B hw hx a) :
    autAdjoinRootXPowSubC w x θ f ∈ AdjoinRoot.cyclicModule B hw hx a := by
  sorry

/-- **Lemma 9.36** (`lem:vanishing-invariants`), the first equality.

Source statement: "$(t^aC)^{\mu_w} = t^aC \cap K$". -/
theorem lem_vanishing_invariants {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ w)
    (f : AdjoinRoot (Polynomial.X ^ w - Polynomial.C x)) :
    (f ∈ AdjoinRoot.cyclicModule B hw hx a ∧ ∀ θ, autAdjoinRootXPowSubC w x θ f = f) ↔
      f ∈ AdjoinRoot.cyclicModule B hw hx a ∧ ∃ k, algebraMap K _ k = f := by
  sorry

end

/-- **Lemma 9.36** (`lem:vanishing-invariants`), the second equality: an element `k` of `K` lies in
$t^a C$ if and only if it is a section of the sheaf of the divisor $-\lceil aD \rceil$.

Source statement: "Set $D := \frac{1}{w}\operatorname{div}(x)$. Then, for every integer $a$, [...]
$t^aC \cap K = \Gamma(\operatorname{Spec}(B),\mathcal{O}_{\operatorname{Spec}(B)}(-\lceil aD
\rceil))$."

The fraction field `K` of `B` is taken to be the function field of $\operatorname{Spec}(B)$, whose
elements are the rational functions by `AlgebraicGeometry.Scheme.genericFunctionsEquiv`.  A section
of the sheaf of a divisor is a rational function with `AlgebraicGeometry.IsDivisorSection`.  The
statement holds for every nonzero `x` in `K`, and it needs neither a root of unity nor that `B`
contains $\mathbb{Q}$. -/
theorem lem_vanishing_invariants_sections {B : CommRingCat.{u}} [IsDomain B] [IsNormal (Spec B)]
    [IsLocallyNoetherian (Spec B)] {w : ℕ} {x : (Spec B).functionField} (hw : w ≠ 0) (hx : x ≠ 0)
    (a : ℤ) (k : (Spec B).functionField) :
    algebraMap (Spec B).functionField (AdjoinRoot (Polynomial.X ^ w - Polynomial.C x)) k ∈
        AdjoinRoot.cyclicModule B hw hx a ↔
      IsDivisorSection (-AlgebraicCycle.roundUp
        (((principalCycle ((Spec B).genericFunctionsEquiv.symm x)).toRat.mapRange
          ((1 / w : ℚ) * ·) (mul_zero _)).mapRange ((a : ℚ) * ·) (mul_zero _))) ⊤
            ((Spec B).genericFunctionsEquiv.symm k) := by
  sorry

end CyclicCovers

end

/-! ### Section 10: klt models -/

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Remark 10.6: rational linear equivalence, ampleness and degrees -/

section Divisors

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- **Remark 10.6** (`rem:klt-models-divisors`), pullbacks: the pullback of `ℚ`-Cartier divisors
along a morphism of normal schemes which maps generic points to generic points preserves `ℚ`-linear
equivalence.

Source statement: "Pullbacks of $\mathbb{Q}$-Cartier $\mathbb{Q}$-divisors along morphisms of models
preserve $\mathbb{Q}$-linear equivalence." -/
theorem rem_klt_models_divisors_pullbacks [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (hh : IsMaximallyDominating h) {D D' : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) (hD' : IsRatCartier D') (hDD' : IsRatLinearlyEquivalent D D') :
    IsRatLinearlyEquivalent (AlgebraicGeometry.ratCartierPullback h hh hD)
      (AlgebraicGeometry.ratCartierPullback h hh hD') := by
  sorry

/-- **Remark 10.6** (`rem:klt-models-divisors`), divisors on the base: every `ℚ`-Cartier divisor on
the spectrum of a local ring is `ℚ`-linearly equivalent to zero.

Source statement: "Since $X$ is local, every $\mathbb{Q}$-Cartier $\mathbb{Q}$-divisor on $X$ is
$\mathbb{Q}$-linearly equivalent to zero." -/
theorem rem_klt_models_divisors_base {R : CommRingCat.{u}} [IsLocalRing R]
    [IsNormal (Spec R)] [IsLocallyNoetherian (Spec R)] {D : AlgebraicCycle (Spec R) ℚ}
    (hD : IsRatCartier D) : IsRatLinearlyEquivalent D 0 := by
  sorry

/-- **Remark 10.6** (`rem:klt-models-divisors`), pullbacks from the base: the pullback of a
`ℚ`-Cartier divisor on the spectrum of a local ring is `ℚ`-linearly equivalent to zero.

Source statement: "Hence, so is its pullback to $V$." -/
theorem rem_klt_models_divisors_pullbacks_from_base {R : CommRingCat.{u}}
    [IsLocalRing R] [IsNormal (Spec R)] [IsLocallyNoetherian (Spec R)] [IsNormal Y]
    [IsLocallyNoetherian Y] (h : Y ⟶ Spec R)
    (hh : IsMaximallyDominating h)
    {D : AlgebraicCycle (Spec R) ℚ} (hD : IsRatCartier D) :
    IsRatLinearlyEquivalent (AlgebraicGeometry.ratCartierPullback h hh hD) 0 := by
  sorry

end Divisors

section Ample

variable {V X : Scheme.{u}}

/-- **Remark 10.6** (`rem:klt-models-divisors`), relative ampleness: over an affine scheme, an
invertible module is relatively ample if and only if it is ample.

Source statement: "Moreover, an invertible $\mathcal{O}_V$-module is ample if, and only if, it is
relatively ample for $\rho$ [Stacks, Tag 01VK]."

In the source, `X` is the spectrum of a local ring and $\rho$ is projective; it is only needed that
`X` is affine.  This is `DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple` of AxiomMath.
-/
theorem rem_klt_models_divisors_relative_ampleness [IsAffine X] (h : V ⟶ X) (L : V.Modules)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 L] :
    DCAG.RelativeAmple.IsRelativelyAmple h L ↔ Scheme.Modules.IsAmple V L := by
  sorry

/-- **Remark 10.6** (`rem:klt-models-divisors`), the independence of `r`: if $E = rD$ is Cartier for
an integer $r \geq 1$, then `D` is ample if and only if $\mathcal{O}_V(E)$ is ample.

Source statement: "Whether $D$ is $\rho$-ample does not depend on the integer $r$ of [Definition
10.5] [Stacks, Tag 01PT]." -/
theorem rem_klt_models_divisors_independence [IsNormal V] [IsLocallyNoetherian V]
    {D : AlgebraicCycle V ℚ} {E : AlgebraicCycle V ℤ}
    {r : ℕ} (hr : 0 < r) (hE : E.toRat = r • D) (hl : E.IsLocallyPrincipal)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)] :
    IsRatAmple D ↔ Scheme.Modules.IsAmple V (divisorSheaf E) := by
  sorry

/-- **Remark 10.6** (`rem:klt-models-divisors`), intersection numbers: for an invertible module `L`
on `V` and a curve `C` in a fibre, the degree of the restriction of `L` to `C` is the intersection
number of `C` with the restriction of `L` to the fibre.

Source statement: "By [Stacks, Tag 0BEY], the degree of an invertible module on a curve $C$ in a
fiber of $\rho$ equals its intersection number with $C$."

For an invertible module on the fibre this is
`AlgebraicGeometry.intersectionNumber_one_eq_invertibleCurveDegree` of AxiomMath. -/
theorem rem_klt_models_divisors_intersection_numbers (h : V ⟶ X) [IsProper h] {w : X}
    {C : Scheme.{u}} (i : C ⟶ h.fiber w) [IsClosedImmersion i] (hC : topologicalKrullDim C ≤ 1)
    (L : V.Modules)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 L] :
    invertibleCurveDegree (X.residueField w) (i ≫ h.fiberToSpecResidueField w) hC
        ((Scheme.Modules.pullback (i ≫ h.fiberι w)).obj L) =
      intersectionNumber (X.residueField w) (h.fiberToSpecResidueField w) i 1 hC
        (fun _ ↦ (Scheme.Modules.pullback (h.fiberι w)).obj L) := by
  sorry

end Ample

/-! ### Remark 10.6 and Lemma 10.14: nef divisors -/

section Nef

variable {V X : Scheme.{u}} [IsNormal V] [IsLocallyNoetherian V]

/-- **Remark 10.6** (`rem:klt-models-divisors`), sums of nef divisors.

Source statement: "Sums of $\rho$-nef divisors are $\rho$-nef." -/
theorem rem_klt_models_divisors_nef_sums {h : V ⟶ X} [IsProper h] {D D' : AlgebraicCycle V ℚ}
    (hD : IsRelativelyNef h D) (hD' : IsRelativelyNef h D') :
    IsRelativelyNef h (D + D') := by
  sorry

/-- **Remark 10.6** (`rem:klt-models-divisors`), ample divisors are nef: the degree of the
restriction of an ample invertible module to a curve in a fibre is positive.

Source statement: "Moreover, $\rho$-ample divisors are $\rho$-nef. Indeed, the restriction of an
ample invertible module to a curve in a fiber is ample. [...] Hence, its degree is positive
[Stacks, Tag 0BEV]."

In the source, `X` is the spectrum of a local ring and $\rho$ is projective; it is enough that
`h` is proper. -/
theorem rem_klt_models_divisors_ample_nef {D : AlgebraicCycle V ℚ} (hD : IsRatAmple D)
    (h : V ⟶ X) [IsProper h] :
    IsRelativelyNef h D := by
  sorry

/-- **Lemma 10.14** (`lem:klt-models-fiber`): let $\pi \colon W \to X$ be a proper birational
morphism of normal schemes with `X` integral and Noetherian, and let `E` be a nonzero effective
`ℚ`-Cartier divisor on `W` with support in the fibre of `x`.  If $-E$ is $\pi$-nef, then the support
of `E` is the fibre of `x`.

Source statement: "Assume \Cref{setup:standing}. Let $\pi\colon W \to X$ be a projective birational
morphism with $W$ normal. Consider a nonzero effective $\mathbb{Q}$-Cartier $\mathbb{Q}$-divisor $E$
on $W$ with $\operatorname{Supp}(E) \subseteq |\pi|^{-1}(x)$. If $-E$ is $\pi$-nef, then
$\operatorname{Supp}(E) = |\pi|^{-1}(x)$."

In Setup 10.1 (`setup:standing`) `X` is the spectrum of a complete normal Noetherian local ring
which contains `ℚ`, has rational singularities and has dimension at least two, and `x` is its closed
point.  Of this it is used that `X` is normal, integral and Noetherian; `x` can be any point, and it
follows that `x` is closed, because the support of `E` is closed and not empty and $\pi$ is proper.
A projective morphism is proper, and this is what is used of $\pi$. -/
theorem lem_klt_models_fiber {W X : Scheme.{u}} [IsNormal X]
    [IsIntegral X] [IsNoetherian X] [IsNormal W] [IsLocallyNoetherian W] (π : W ⟶ X) [IsProper π]
    (hπ : IsBirational π) {x : X} {E : AlgebraicCycle W ℚ} (hE : 0 ≤ E)
    (hE0 : E ≠ 0) (hC : IsRatCartier E) (hsupp : (E.closedSupport : Set W) ⊆ π ⁻¹' {x})
    (hnef : IsRelativelyNef π (-E)) : (E.closedSupport : Set W) = π ⁻¹' {x} := by
  sorry

end Nef

/-! ### Remark 10.8, Lemma 10.9 (1) and Lemma 10.11: models -/

section Models

open NormalModel

variable {X : Scheme.{u}}

/-- **Remark 10.8** (`rem:klt-models-center`), the first claim: a prime divisor of `V` is not
exceptional over `X` if and only if it is the strict transform of a prime divisor of `X`.

Source statement: "By \Cref{lem:vanishing-strict}, the prime divisors of $V$ which are not
exceptional over $X$ are the strict transforms $\rho^{-1}_\ast\Gamma$ of the prime divisors $\Gamma$
of $X$." -/
theorem rem_klt_models_center [IsNoetherian X] [IsNormal X] (V : NormalModel X)
    {y : V.scheme} (hy : coheight y = 1) : ¬ V.IsExceptionalOverBase y ↔
      ∃ (w : X) (hw : coheight w = 1), y = strictTransform V.ρ V.isBirational hw := by
  sorry

/-- **Remark 10.8** (`rem:klt-models-center`), the second claim: a prime divisor and its birational
transform have the same center.

Source statement: "If a prime divisor of a model is the birational transform of a prime divisor $P$
of $V$, then the two prime divisors have the same center." -/
theorem rem_klt_models_center_transform [IsIntegral X] [X.IsSeparated] {V V' : NormalModel X}
    {y : V.scheme} {y' : V'.scheme} (h : IsBirationalTransform y y') :
    V'.center y' = V.center y := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (1), the first claim: two points of a model with
the same local ring in the function field of `X` are equal.

Source statement: "Two prime divisors of $V$ with the same local ring in $K$ are equal."

The points need not have codimension one, and `X` is any separated integral scheme. -/
theorem lem_klt_models_transforms_unique [IsIntegral X] [X.IsSeparated] (V : NormalModel X) :
    Function.Injective V.localSubring := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (1), the second claim: along a morphism of models
`ψ : V' ⟶ V`, the prime divisors of `V'` that are birational transforms of prime divisors of `V` are
the strict transforms.

Source statement: "If $\psi\colon V^\prime \to V$ is a morphism of models, then the prime divisors
of $V^\prime$ which are birational transforms of prime divisors of $V$ are the strict transforms
$\psi^{-1}_\ast P$." -/
theorem lem_klt_models_transforms_unique_strict_transforms [IsIntegral X] [IsNoetherian X]
    [X.IsSeparated] {V V' : NormalModel X} (ψ : V' ⟶ V) {y' : V'.scheme} :
    (∃ y : V.scheme, IsBirationalTransform y y') ↔ ∃ (y : V.scheme) (hy : coheight y = 1),
      y' = strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (1), the third claim: along a morphism of models
`ψ : V' ⟶ V`, the strict transform of a prime divisor of `V` is its birational transform.

Source statement: "In this case, $\psi^{-1}_\ast P$ is the birational transform of $P$ for every
prime divisor $P$ of $V$." -/
theorem lem_klt_models_transforms_unique_transform [IsIntegral X] [IsNoetherian X]
    {V V' : NormalModel X} (ψ : V' ⟶ V) {y : V.scheme} (hy : coheight y = 1) :
    IsBirationalTransform y (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy) := by
  sorry

/-- **Lemma 10.11** (`lem:klt-models-push`), (1), the second equality: the pushforward of the
divisor of a rational function is the divisor of that function.  The rational functions on the
models are the pullbacks of those on `X`.

Source statement: "Moreover, $\psi_\ast\operatorname{div}_{V^\prime}(f) = \operatorname{div}_V(f)$
for every nonzero $f \in K$." -/
theorem lem_klt_models_push_push_functions [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
    {V' V : NormalModel X} (ψ : V' ⟶ V) (f : X.GenericFunctions) :
    V'.birationalTransform V
        (principalCycle (V'.ρ.genericPullback V'.isBirational.isMaximallyDominating f)) =
      principalCycle (V.ρ.genericPullback V.isBirational.isMaximallyDominating f) := by
  sorry

/-- **Lemma 10.11** (`lem:klt-models-push`), (2): a `ℚ`-divisor on `V'` which is `ℚ`-linearly
equivalent to zero and has pushforward zero is zero.

Source statement: "Let $\Xi$ be a $\mathbb{Q}$-divisor on $V^\prime$ such that
$\Xi \sim_{\mathbb{Q}} 0$ and $\psi_\ast\Xi = 0$. Then $\Xi = 0$." -/
theorem lem_klt_models_push_zero [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
    {V' V : NormalModel X} (ψ : V' ⟶ V) {Ξ : AlgebraicCycle V'.scheme ℚ}
    (h : IsRatLinearlyEquivalent Ξ 0) (h0 : V'.birationalTransform V Ξ = 0) : Ξ = 0 := by
  sorry

end Models

/-! ### Remark 10.4, Lemma 10.9 (2) and (3) and Lemma 10.11 (1): canonical divisors -/

section CanonicalDivisors

open NormalModel DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {X : Scheme.{u}}

/-- **Remark 10.4 (1)** (`subsec:klt-models-conventions-unique`): there is at most one morphism
between two models.

Source statement: "There exists at most one morphism between two models." -/
theorem subsec_klt_models_conventions_unique [IsIntegral X] (V' V : NormalModel X) :
    Subsingleton (V' ⟶ V) := by
  sorry

/-- **Remark 10.4 (1)** (`subsec:klt-models-conventions-unique`), the second claim: a morphism of
models is proper.

Source statement: "Such a morphism is proper because $V^\prime$ is proper and $V$ is separated over
$X$." -/
theorem subsec_klt_models_conventions_unique_proper {V V' : NormalModel X} (ψ : V' ⟶ V) :
    IsProper (Hom.scheme ψ) := by
  sorry

/-- **Remark 10.4 (1)** (`subsec:klt-models-conventions-unique`), the third claim: a morphism of
models is birational.

Source statement: "By [Lemma 8.4 (3)], it is birational." -/
theorem subsec_klt_models_conventions_unique_birational [IsIntegral X] {V' V : NormalModel X}
    (ψ : V' ⟶ V) : IsBirational (Hom.scheme ψ) := by
  sorry

/-- **Remark 10.4 (2)** (`subsec:klt-models-conventions-dominate`), for normal models: any two
models are dominated by a third one.

Source statement: "For two models $V$ and $V^\prime$, there exist a regular model
$V^{\prime\prime}$ and morphisms of models $V^{\prime\prime} \to V$ and
$V^{\prime\prime} \to V^\prime$."

The model $V^{\prime\prime}$ is normal, and proper and birational over `X`; the print has regular,
which needs Lemma 8.8. -/
theorem subsec_klt_models_conventions_dominate_normal [IsNoetherian X] [IsNormal X]
    (hX : IsExcellentScheme X) (V V' : NormalModel X) :
    ∃ V'' : NormalModel X, Nonempty (V'' ⟶ V) ∧ Nonempty (V'' ⟶ V') := by
  sorry

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] {ω : quasiCoherentDerivedCategory X}
  (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) {V V' V'' : NormalModel X}

/-- **Remark 10.4 (3)** (`subsec:klt-models-conventions-canonical`), the canonical divisor of `V'`.

Source statement: "Let $\psi\colon V^\prime \to V$ be a morphism of models. By [Lemma 9.10 (1)],
$K_{V^\prime}$ is the canonical divisor associated with $\psi$, the dualizing complex
$\rho^!\omega^\bullet_X$ of $V$, and the rational section which defines $K_V$." -/
theorem subsec_klt_models_conventions_canonical_divisor (ψ : V' ⟶ V) :
    canonicalDivisor V'.ρ V'.isBirational hω s =
      canonicalDivisor (Hom.scheme ψ) (isBirational_scheme ψ)
        (isDualizingComplex_properShriek V.ρ ω hω) (s.properShriek V.ρ V.isBirational hω) := by
  sorry

/-- **Remark 10.4 (3)** (`subsec:klt-models-conventions-canonical`), strict transforms.

Source statement: "In particular, $\operatorname{coeff}_{\psi^{-1}_\ast P}(K_{V^\prime}) =
\operatorname{coeff}_P(K_V)$ for every prime divisor $P$ of $V$." -/
theorem subsec_klt_models_conventions_canonical_strict_transforms (ψ : V' ⟶ V) {y : V.scheme}
    (hy : coheight y = 1) :
    canonicalDivisor V'.ρ V'.isBirational hω s
        (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy) =
      canonicalDivisor V.ρ V.isBirational hω s y := by
  sorry

/-- **Remark 10.4 (3)** (`subsec:klt-models-conventions-canonical`), discrepancies: the coefficients
of $K_{V'} - \psi^*(K_V + B)$ are the discrepancies of $(V, B)$, computed with the dualizing complex
$\rho^!\omega$ of `V` and the rational section which defines $K_V$.

Source statement: "Moreover, let $B$ be a $\mathbb{Q}$-divisor on $V$ such that $K_V + B$ is
$\mathbb{Q}$-Cartier. Then $K_{V^\prime} - \psi^\ast(K_V + B) = \sum_F a(F,V,B)F$, where the sum
runs over all prime divisors $F$ of $V^\prime$." -/
theorem subsec_klt_models_conventions_canonical_discrepancies (ψ : V' ⟶ V)
    {B : AlgebraicCycle V.scheme ℚ}
    (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B)) (y : V'.scheme) :
    canonicalDivisor V'.ρ V'.isBirational hω s y -
        ratCartierPullback (Hom.scheme ψ) (isBirational_scheme ψ).isMaximallyDominating hB y =
      discrepancy (Hom.scheme ψ) (isBirational_scheme ψ) (isDualizingComplex_properShriek V.ρ ω hω)
        (s.properShriek V.ρ V.isBirational hω) hB y := by
  sorry

/-- **Lemma 10.11** (`lem:klt-models-push`), (1), the first equality: the pushforward of the
canonical divisor is the canonical divisor.

Source statement: "We have $\psi_\ast K_{V^\prime} = K_V$."

The pushforward $\psi_*D$ is the birational transform of `D`. -/
theorem lem_klt_models_push_push_canonical [X.IsSeparated] (ψ : V' ⟶ V) :
    V'.birationalTransform V (canonicalDivisor V'.ρ V'.isBirational hω s) =
      canonicalDivisor V.ρ V.isBirational hω s := by
  sorry

variable [X.IsSeparated] {B : AlgebraicCycle V.scheme ℚ}
  (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B))

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (2), the first claim: a prime divisor and its
birational transform have the same coefficient in the canonical divisors.

Source statement: "If a prime divisor $P^\prime$ of $V^\prime$ is the birational transform of a
prime divisor $P$ of $V$, then $\operatorname{coeff}_{P^\prime}(K_{V^\prime}) =
\operatorname{coeff}_P(K_V)$." -/
theorem lem_klt_models_transforms_canonical_coefficients (hX : IsExcellentScheme X) {y : V.scheme}
    {y' : V'.scheme} (h : IsBirationalTransform y y') :
    canonicalDivisor V'.ρ V'.isBirational hω s y' =
      canonicalDivisor V.ρ V.isBirational hω s y := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (2), the second claim: the birational transform of
the canonical divisor to a model without new prime divisors is the canonical divisor.

Source statement: "If each prime divisor of $V^\prime$ is the birational transform of a prime
divisor of $V$, then the birational transform of $K_V$ is $K_{V^\prime}$." -/
theorem lem_klt_models_transforms_canonical_divisors (hX : IsExcellentScheme X)
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y') :
    V.birationalTransform V' (canonicalDivisor V.ρ V.isBirational hω s) =
      canonicalDivisor V'.ρ V'.isBirational hω s := by
  sorry

omit [IsNormal X] in
/-- **Lemma 10.9** (`lem:klt-models-transforms`), (2), the third claim: the birational transform of
the divisor of a rational function to a model without new prime divisors is the divisor of that
function.  The rational functions on the models are the pullbacks of those on `X`.

Source statement: "In this case, the birational transform of $\operatorname{div}_V(f)$ is
$\operatorname{div}_{V^\prime}(f)$ for every nonzero $f \in K$."

It is not needed that `X` is normal. -/
theorem lem_klt_models_transforms_canonical_functions
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y')
    (f : X.GenericFunctions) :
    V.birationalTransform V'
        (principalCycle (V.ρ.genericPullback V.isBirational.isMaximallyDominating f)) =
      principalCycle (V'.ρ.genericPullback V'.isBirational.isMaximallyDominating f) := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (2), the last claim: birational transforms to a
model without new prime divisors preserve `ℚ`-linear equivalence.

Source statement: "Moreover, birational transforms from $V$ to $V^\prime$ then preserve
$\mathbb{Q}$-linear equivalence." -/
theorem lem_klt_models_transforms_canonical_equivalence
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y')
    {D D' : AlgebraicCycle V.scheme ℚ} (h : IsRatLinearlyEquivalent D D') :
    IsRatLinearlyEquivalent (V.birationalTransform V' D) (V.birationalTransform V' D') := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (3), the first claim: the coefficient of
$K_{V''} - p^*(K_V + B)$ at the strict transform of a prime divisor `F` of `V'` depends only on the
local ring at the generic point of `F`.

Source statement: "Let $F$ be a prime divisor of $V^\prime$ and $B$ an effective
$\mathbb{Q}$-divisor on $V$ such that $K_V + B$ is $\mathbb{Q}$-Cartier. For morphisms
$p\colon V^{\prime\prime} \to V$ and $p^\prime\colon V^{\prime\prime} \to V^\prime$ from a model
$V^{\prime\prime}$, the coefficient of $K_{V^{\prime\prime}} - p^\ast(K_V + B)$ at
$(p^\prime)^{-1}_\ast F$ depends only on the local ring of $V^\prime$ at the generic point of $F$."

Two prime divisors $F_1$ and $F_2$ of models $V_1$ and $V_2$ are compared, with models $V'_1$ and
$V'_2$ which dominate them and `V`.  It is not needed that `B` is effective. -/
theorem lem_klt_models_transforms_discrepancy_independence (hX : IsExcellentScheme X)
    {V₁ V₂ V₁' V₂' : NormalModel X} (p₁ : V₁' ⟶ V) (p₁' : V₁' ⟶ V₁) (p₂ : V₂' ⟶ V)
    (p₂' : V₂' ⟶ V₂) {y₁ : V₁.scheme} {y₂ : V₂.scheme} (hy₁ : coheight y₁ = 1)
    (hy₂ : coheight y₂ = 1) (h : V₁.localSubring y₁ = V₂.localSubring y₂) :
    canonicalDivisor V₁'.ρ V₁'.isBirational hω s
          (strictTransform (Hom.scheme p₁') (isBirational_scheme p₁') hy₁) -
        ratCartierPullback (Hom.scheme p₁) (isBirational_scheme p₁).isMaximallyDominating hB
          (strictTransform (Hom.scheme p₁') (isBirational_scheme p₁') hy₁) =
      canonicalDivisor V₂'.ρ V₂'.isBirational hω s
          (strictTransform (Hom.scheme p₂') (isBirational_scheme p₂') hy₂) -
        ratCartierPullback (Hom.scheme p₂) (isBirational_scheme p₂).isMaximallyDominating hB
          (strictTransform (Hom.scheme p₂') (isBirational_scheme p₂') hy₂) := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (3), the number $a(F, V, B)$: it is the
coefficient of $K_{V''} - p^*(K_V + B)$ at the strict transform of `F`, for all morphisms `p` and
`p'` from a model `V''` to `V` and `V'`.

Source statement: "Denote it by $a(F,V,B)$." -/
theorem lem_klt_models_transforms_discrepancy_value (hX : IsExcellentScheme X) (p : V'' ⟶ V)
    (p' : V'' ⟶ V') {y : V'.scheme} (hy : coheight y = 1) :
    canonicalDivisor V''.ρ V''.isBirational hω s
          (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) -
        ratCartierPullback (Hom.scheme p) (isBirational_scheme p).isMaximallyDominating hB
          (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) =
      NormalModel.discrepancy hX hω s hB hy := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (3), the second claim: the discrepancy of the
birational transform of a prime divisor `P` of `V` is minus the coefficient of `B` at `P`.

Source statement: "If $F$ is the birational transform of a prime divisor $P$ of $V$, then
$a(F,V,B) = -\operatorname{coeff}_P(B)$."

It is not needed that `B` is effective. -/
theorem lem_klt_models_transforms_discrepancy_transforms (hX : IsExcellentScheme X) {y : V.scheme}
    {y' : V'.scheme} (h : IsBirationalTransform y y') :
    NormalModel.discrepancy hX hω s hB h.coheight_eq_one' = -B y := by
  sorry

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (3), the last claim: for an effective `ℚ`-divisor
`B`, the pair `(V, B)` is klt if and only if $a(F, V, B) > -1$ for every prime divisor `F` of every
model.

Source statement: "Moreover, the pair $(V,B)$ is klt if, and only if, $a(F,V,B) > -1$ for every
prime divisor $F$ of every model." -/
theorem lem_klt_models_transforms_discrepancy_klt (hX : IsExcellentScheme X) (hw : B.IsWeilDivisor)
    (h0 : 0 ≤ B) :
    IsKltPair B ↔ ∀ (V' : NormalModel X) (y : V'.scheme) (hy : coheight y = 1),
      -1 < NormalModel.discrepancy hX hω s hB hy := by
  sorry

end CanonicalDivisors

/-! ### Lemma 10.12: birational morphisms and function fields -/

section FunctionFields

/-- **Lemma 10.12** (`lem:klt-models-birational`): a proper morphism of integral Noetherian schemes
that maps the generic point to the generic point and induces an isomorphism of function fields is
birational.

Source statement: "Let $\psi\colon V \to T$ be a proper morphism of integral Noetherian schemes.
Suppose that $\psi$ maps the generic point of $V$ to the generic point of $T$ and induces an
isomorphism of function fields. Then $\psi$ is birational (see \Cref{def:birational-morphism})."

A morphism of integral schemes is dominant if and only if it maps the generic point to the generic
point (`AlgebraicGeometry.map_genericPoint_of_isDominant`).  The scheme `V` is Noetherian because it
is proper over `T`.  That `ψ` is birational in the sense of [Stacks, Tag 01RO] is AxiomMath's
`AlgebraicGeometry.isBirational_of_bijective_functionFieldMap`. -/
theorem lem_klt_models_birational {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {V T : BigFppfOver B S hS} (ψ : V ⟶ T)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map ψ)]
    [IsDominant ((BigFppfOver.toScheme B S hS).map ψ)]
    (h : Function.Bijective (functionFieldMap ((BigFppfOver.toScheme B S hS).map ψ))) :
    DCAG.AlgebraicSpace.IsBirationalHom (schemeSpaceMap ψ) := by
  sorry

end FunctionFields

/-! ### Lemma 10.13: supports of effective divisors -/

section Support

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]
  {E : AlgebraicCycle W ℚ} {n : ℕ} {Ω : W.Opens} {g : W.GenericFunctions}

/-- **Lemma 10.13** (`lem:klt-models-support`), the first claim: a local equation of an effective
divisor is regular.

Source statement: "Let $W$ be a normal Noetherian scheme and $E$ an effective $\mathbb{Q}$-Cartier
$\mathbb{Q}$-divisor on $W$. Suppose that $n \geq 1$ is an integer such that $nE$ is a Cartier
divisor. Define $g$ to be a rational function on an open subset $\Omega \subseteq W$ with
$nE|_\Omega = \operatorname{div}(g)$. Then $g$ is regular on $\Omega$." -/
theorem lem_klt_models_support (hg : IsLocalEquation E n Ω g) (hE : 0 ≤ E) :
    ∃ s : Γ(W, Ω), ∀ (η : genericPoints W) (hη : η.1 ∈ Ω),
      W.presheaf.germ Ω η.1 hη s = g η := by
  sorry

/-- **Lemma 10.13** (`lem:klt-models-support`), the second claim: the local equation `g` is a unit
in the local ring at a point `w` of `Ω` if and only if `w` is not in the support of `E`.  Here `s`
is the section of the structure sheaf given by `g`.

Source statement: "Moreover, for a point $w \in \Omega$, the function $g$ is a unit in
$\mathcal{O}_{W,w}$ if, and only if, $w \not\in \operatorname{Supp}(E)$." -/
theorem lem_klt_models_support_units (hg : IsLocalEquation E n Ω g) (hn : 0 < n) {s : Γ(W, Ω)}
    (hs : ∀ (η : genericPoints W) (hη : η.1 ∈ Ω), W.presheaf.germ Ω η.1 hη s = g η) {w : W}
    (hw : w ∈ Ω) : IsUnit (W.presheaf.germ Ω w hw s) ↔ w ∉ E.closedSupport := by
  sorry

/-- **Lemma 10.13** (`lem:klt-models-support`), the third claim: the support of the pullback of an
effective `ℚ`-Cartier divisor is the inverse image of its support.

Source statement: "Furthermore, $\operatorname{Supp}(h^\ast E) = |h|^{-1}(\operatorname{Supp}(E))$
for every morphism $h\colon Y \to W$ from a normal Noetherian scheme which maps every generic point
of $Y$ to a generic point of $W$." -/
theorem lem_klt_models_support_pullbacks [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (hh : IsMaximallyDominating h) (hC : IsRatCartier E) (hE : 0 ≤ E) :
    ((ratCartierPullback h hh hC).closedSupport : Set Y) = h ⁻¹' E.closedSupport := by
  sorry

end Support

/-! ### Remark 10.15: the ideal of a rounded divisor -/

section RoundedIdeal

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- **Remark 10.15** (`rem:klt-models-round`), the first claim: for an effective `ℚ`-divisor `G` on
a regular scheme `Y`, the ideal $\mathcal{O}_Y(-\lceil G \rceil)$ of $\mathcal{O}_Y$ is invertible.
In AxiomMath's words, it is the ideal of an effective Cartier divisor.

Source statement: "Let $G$ be an effective $\mathbb{Q}$-divisor on a regular integral Noetherian
scheme $Y$. The Weil divisors on $Y$ are Cartier [Stacks, Tags 0AG0 and 0AGA]. Hence,
$\mathcal{O}_Y(-\lceil G \rceil)$ is an invertible ideal of $\mathcal{O}_Y$." -/
theorem rem_klt_models_round [IsNormal Y] [IsLocallyNoetherian Y] (hY : IsRegular Y)
    {G : AlgebraicCycle Y ℚ} (hG : G.IsWeilDivisor) (h0 : 0 ≤ G) :
    DCAG.Divisors.IsEffectiveCartierDivisor (divisorIdeal (-G.roundUp)) := by
  sorry

/-- **Remark 10.15** (`rem:klt-models-round`), Weil divisors on a regular scheme: they are Cartier.

Source statement: "The Weil divisors on $Y$ are Cartier [Stacks, Tags 0AG0 and 0AGA]." -/
theorem rem_klt_models_round_cartier [IsNormal Y] [IsLocallyNoetherian Y] (hY : IsRegular Y)
    {D : AlgebraicCycle Y ℤ} (hD : D.IsWeilDivisor) : D.IsLocallyPrincipal := by
  sorry

/-- **Remark 10.15** (`rem:klt-models-round`), the local sections: over an affine open subset `U`,
the sections of the ideal $\mathcal{O}_W(D)$ are the functions `t` on `U` with
$\operatorname{ord}_F(t) \geq -\operatorname{coeff}_F(D)$ for every prime divisor `F` which meets
`U`. The function `t` is given by its germs `f` at the generic points, and there is no condition on
the components on which it is zero.

Source statement: "Its local sections are the functions $t$ with
$\operatorname{ord}_F(t) \geq \lceil \operatorname{coeff}_F(G) \rceil$ for every prime divisor $F$
(see [Definition 9.2 (1)])."

This is the case $D = -\lceil G \rceil$. -/
theorem rem_klt_models_round_sections {D : AlgebraicCycle W ℤ} (h0 : D ≤ 0)
    (U : W.affineOpens) {t : Γ(W, U)} {f : W.GenericFunctions}
    (hf : ∀ (η : genericPoints W) (hη : η.1 ∈ U.1), W.presheaf.germ U.1 η.1 hη t = f η) :
    t ∈ (divisorIdeal D).ideal U ↔ IsDivisorSection D U f := by
  sorry

end RoundedIdeal

end

/-! ### Reminder 11.1: algebraic spaces over the rational numbers -/

section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing DCAG.Duality
open DCAG.AlgebraicSpace

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- **Reminder 11.1** (`remind:spaces-local`), spaces over `ℚ`: let `X` be a Noetherian algebraic
space over `ℚ` and `x` a geometric point of `X`.  The completion of the étale local ring of `X` at
`x` is an excellent `ℚ`-algebra with a dualizing complex.

Source statement: "If $X$ is over $\mathbb{Q}$, then $\widehat{\mathcal{O}_{X,\overline{x}}}$ is an
excellent $\mathbb{Q}$-algebra with a dualizing complex [...]. Thus, if
$\widehat{\mathcal{O}_{X,\overline{x}}}$ is normal, then [Definition 9.9] applies to its spectrum."

The dualizing complex is one on the spectrum of the completion.  That the spectrum is an excellent
scheme over `ℚ` with a dualizing complex is what Definition 9.9 asks of a normal Noetherian
scheme. -/
theorem remind_spaces_local_rational (hX : IsNoetherianSpace X) (hQ : IsOverRat X)
    (x : GeometricPoint B S hS X.1) :
    letI A := AdicCompletion (maximalIdeal (Space.etaleLocalRing B S hS X.1 x))
      (Space.etaleLocalRing B S hS X.1 x)
    IsExcellent A ∧ Nonempty (ℚ →+* A) ∧ IsExcellentOverRat (Spec (.of A)) ∧
      ∃ (_ : IsNoetherianRing A) (ω : quasiCoherentDerivedCategory (Spec (.of A))),
        IsDualizingComplex ω.obj := by
  sorry

end

/-! ### Toric schemes over an algebraic space -/

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.DirectImageLocalization DCAG.Toric
open scoped TensorProduct

universe u v

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- **Lemma B.7** (`lem:cd2-composition`): let `a : V ⟶ W` and `b : W ⟶ X` be proper morphisms of
Noetherian algebraic spaces and `T ⊆ |X|` a closed subset.  If `Φ^{|b|⁻¹(T)}_a` is an equivalence,
then `Φ^T_{b ∘ a}` is an equivalence if and only if `Φ^T_b` is.

Source statement: "Let $a\colon V \to W$ and $b\colon W \to X$ be proper morphisms of Noetherian
algebraic spaces and $T \subseteq |X|$ be a closed subset. Suppose that $\Phi^{|b|^{-1}(T)}_a$ is an
equivalence. Then $\Phi^T_{b \circ a}$ is an equivalence if, and only if, $\Phi^T_b$ is an
equivalence."

That `V` is Noetherian and that `|b|⁻¹(T)` is closed follow from the other hypotheses. -/
theorem lem_cd2_composition {V W : AlgebraicSpaces B S hS} {a : V ⟶ W} {b : W ⟶ X}
    (hW : IsNoetherianSpace W) (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T) (hbT : IsClosed (ptsMap b ⁻¹' T))
    (h : (quotientPush a hW ha hbT).IsEquivalence) :
    (quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).IsEquivalence ↔
      (quotientPush b hX hb hT).IsEquivalence := by
  sorry

section Toric

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : Type u} [CommRing R] (b : S ⟶ Spec (.of R))
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Δ Δ' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] [IsFan Δ']

/-- **Reminder B.1** (`remind:cd2-toric`), the last sentence: if `X` is a Noetherian algebraic
space, then so is $X_Δ ×_{\mathrm{Spec}\,R} X$.

Source statement: "Hence, $X_\Delta \times_{\operatorname{Spec}(\mathbb{Z})} B$ is a Noetherian
algebraic space for every Noetherian algebraic space $B$ [...]."

Here `X` is an algebraic space over a scheme `S` over `Spec R`, and `toricProduct b Δ X` is the
product over `S` of $X_Δ ×_{\mathrm{Spec}\,R} S$ and `X`.  The source has `R = ℤ`. -/
theorem remind_cd2_toric_noetherian (hX : IsNoetherianSpace X) :
    IsNoetherianSpace (toricProduct b Δ X) := by
  sorry

/-- **Lemma B.6** (`lem:cd2-toric-step`): let `Δ` be a fan, `u` an element of `M`, and `X` a
Noetherian algebraic space.  For the morphism `g` of toric schemes given by the refinement $Δ_u$ of
`Δ`, the morphism $g × \mathrm{id}_X$ is a proper morphism of Noetherian algebraic spaces with
`𝒪 ≅ R(g × id)_*𝒪`, and its fibres have dimension at most one.

Source statement: "Then [$g \times \operatorname{id}_B$] is a proper morphism of Noetherian
algebraic spaces which satisfies the condition of [Definition 2.7]. Moreover, the fibers of
$g \times \operatorname{id}_B$ have dimension at most one."

That $Δ_u$ is a fan and a refinement of `Δ` is Lemma B.3.  The morphism `g` is the one of
Lemma B.5 (1). -/
theorem lem_cd2_toric_step (u : M) [IsFan (cutFan Δ u)] (h : IsRefinement (cutFan Δ u) Δ)
    (hX : IsNoetherianSpace X) :
    IsNoetherianSpace (toricProduct b (cutFan Δ u) X) ∧
      ∃ hN : IsNoetherianSpace (toricProduct b Δ X),
        IsProperHom (toricProductMap b h X) ∧ IsStructureUnitIso (toricProductMap b h X) ∧
          FibreDimensionLE (toricProductMap b h X) hN.2.1 1 := by
  sorry

/-- **Theorem B.8** (`thm:cd2-toric`): let `X` be a Noetherian algebraic space, `Δ` a fan, and `Δ'`
a refinement of `Δ` with morphism `f` of toric schemes.  Then $f × \mathrm{id}_X$ is a proper
morphism of Noetherian algebraic spaces with `𝒪 ≅ R(f × id)_*𝒪`, and `Φ^Z_{f × id}` is an
equivalence for every closed subset `Z` of $|X_Δ ×_{\mathrm{Spec}\,R} X|$.

Source statement: "Let $B$ be a Noetherian algebraic space, $\Delta$ be a fan, and $\Delta^\prime$
be a refinement of $\Delta$. [...] Then [$f \times \operatorname{id}_B$] is a proper morphism of
Noetherian algebraic spaces which satisfies the condition of [Definition 2.7]. Moreover,
$\Phi^Z_{f \times \operatorname{id}_B}$ is an equivalence for every closed subset
$Z \subseteq |X_\Delta \times_{\operatorname{Spec}(\mathbb{Z})} B|$."

The morphism `f` is the one of Lemma B.5 (1).  The source has `R = ℤ`. -/
theorem thm_cd2_toric (h : IsRefinement Δ' Δ) (hX : IsNoetherianSpace X) :
    IsNoetherianSpace (toricProduct b Δ' X) ∧
      ∃ (hN : IsNoetherianSpace (toricProduct b Δ X)) (hf : IsProperHom (toricProductMap b h X)),
        IsStructureUnitIso (toricProductMap b h X) ∧
          ∀ {Z : Set (Pts (toricProduct b Δ X))} (hZ : IsClosed Z),
            (quotientPush (toricProductMap b h X) hN hf hZ).IsEquivalence := by
  sorry

end Toric

end

end Lan26m
