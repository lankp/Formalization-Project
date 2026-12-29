/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentMayerVietoris
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectUnion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentStandardModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingBaseChange.FibreDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedDualizingTransitivity
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpens
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpensOfShriek
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Duality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.ClosedImmersionNormalizedStalk
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexAffineCover
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingModelSliceSite
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.NormalizedDualizingComplexNagataCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.ProperOverLocalBase
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.RegularShiftedInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Formalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NagataFormalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NormalizedProper
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.OpenImmersionComposition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekChartModels
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransportModels
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedSingleSelfField
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.SelfExtOnACollectionOfOpens
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.Pullback
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.QuasiCoherent.SigmaSummands
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreOfOpenRestriction

/-!
# The dualizing complex of a scheme over a field is normalized at the closed points

Let `p : X ⟶ Spec k` be a separated morphism of finite type from a scheme to the spectrum of a
field.  The derived stalk of $p^!\mathcal{O}_{\operatorname{Spec}(k)}$ at a closed point `x` is a
normalized dualizing complex of $\mathcal{O}_{X,x}$.

## Main results

* `DCAG.Duality.isNormalizedDualizingComplex_derivedStalk_upperShriek_of_field`: the statement
  above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AWJ, 0AWL.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- At every point `s` of the spectrum of a field, the derived stalk of the structure sheaf is a
normalized dualizing complex: it is $K[0]$ for the field
$K = \mathcal{O}_{\operatorname{Spec}(k),s}$. -/
theorem isNormalizedDualizingComplex_derivedStalkOfComplex_single_unit (k : Type u) [Field k]
    (s : Spec (.of k)) :
    Dualizing.IsNormalizedDualizingComplex.{u, u} (derivedStalkOfComplex s
      ((HomologicalComplex.single (Spec (.of k)).Modules (ComplexShape.up ℤ) 0).obj
        (SheafOfModules.unit _ : (Spec (.of k)).Modules))) := by
  let L : (Spec (.of k)).Modules := SheafOfModules.unit _
  let e₁ : (schemeStalkModuleFunctor s).obj L ≅
      ModuleCat.of ((Spec (.of k)).presheaf.stalk s) ((Spec (.of k)).presheaf.stalk s) :=
    (show schemeStalkModuleFunctor s ≅ DCAG.ModuleSkyscraper.modulesStalkFunctor _ s from
      restrictScalarsStalkFunctorIso s).app L ≪≫
      (DCAG.Divisors.nonempty_stalk_linearEquiv_of_isInvertible L s).some.toModuleIso
  refine (Dualizing.isNormalizedDualizingComplex_congr.{u, u} ?_).2
    (Dualizing.isNormalizedDualizingComplex_single_self_of_isField (isField_stalk_Spec_field k s))
  exact DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (schemeStalkModuleFunctor s)
        (ComplexShape.up ℤ) 0).app L) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e₁

end Standard

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsSeparated p]
  [LocallyOfFiniteType p] [QuasiCompact p]

/-- **The dualizing complex of a scheme over a field is normalized at the closed points** (Stacks
0AWL).  Let `p : X ⟶ Spec k` be separated and of finite type, `x` a closed point of `X` and `E` a
complex which represents $p^!\mathcal{O}_{\operatorname{Spec}(k)}$.  Then the complex of stalks
$E_x$ is a normalized dualizing complex of $\mathcal{O}_{X,x}$.  The functor $p^!$ is taken at the
compactification `nagataCompactification`. -/
theorem isNormalizedDualizingComplex_derivedStalk_upperShriek_of_field {x : X}
    (hx : IsClosed ({x} : Set X)) (E : CochainComplex X.Modules ℤ)
    (e : (@DerivedCategory.Q _ _ _ (Scheme.Modules.hasDerivedCategory X)).obj E ≅
      haveI := isNoetherian_spec_of_field k
      ((schemeShriek (ftsHomToBase p) (nagataCompactification p (isShriekable_of_field p))).obj
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj) :
    haveI := (isFiniteTypeOverNoetherian_of_field p).source_noetherian
    Dualizing.IsNormalizedDualizingComplex.{u, u}
      (@derivedStalkOfComplex X x (HasDerivedCategory.standard _) E) := by
  have hp := isFiniteTypeOverNoetherian_of_field p
  have := isNoetherian_spec_of_field k
  have := hp.source_noetherian
  let ωS := derivedStructureSheafPlus (Spec (.of k))
  have h := NormalizedOnOpens.exists_isAffine_restrict_iso_upperShriek nagataCompactification
    (NormalizedOnOpens.ofShriek UpperShriek.nagata hp (isShriekable_of_field p) ωS)
  refine isNormalizedDualizingComplex_derivedStalkOfComplex p ωS.obj
    (isDualizingComplex_derivedStructureSheafPlus_of_field k) _ h x hx
    ⟨_, ⟨((@DerivedCategory.singleFunctorIsoCompQ _ _ _ (Scheme.Modules.hasDerivedCategory _) 0).app
      (SheafOfModules.unit _ : (Spec (.of k)).Modules)).symm⟩,
      isNormalizedDualizingComplex_derivedStalkOfComplex_single_unit k (p x)⟩ E ⟨e⟩

end DCAG.Duality
