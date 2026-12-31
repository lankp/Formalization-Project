/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleCohomology/IsoDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.DegreeZero
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.TopRow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.LocalModel
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.Exactness
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import Preliminaries.DerivedCategories.RightDerivedDelta
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.CohomologyOfSchemes.MiddleVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.TopVanishing
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.GradedIsoCohomology
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import SchemeTheory.PropertiesOfSchemes.AffineSections
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import SchemeTheory.CohomologyOfSchemes.InternalHomCoherent.AffineSections
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.CohomologyOfSchemes.SchemeOpenRestriction.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SlicePowerRestriction
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerArbitraryIndex
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.HigherDirectImageFiniteLocallyFree
public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.Categories.Monoidal.Rigid
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.OnSpace
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.DirectImageDelta
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraToAlgebraSheaf
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.UniversalProperty
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.ConstructionsOfSchemes.PsiCompat.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Basic
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj
public import Preliminaries.SheavesOnSpaces.ChartTransNonNested.Glue
public import SchemeTheory.ConstructionsOfSchemes.TwistUnique.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompTwistMap.Generic
public import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Basic
public import SchemeTheory.LimitsOfSchemes.AffineTilde

/-!
# Higher direct images along an isomorphism of schemes over a base

Let `p : X ⟶ S` and `p' : X' ⟶ S` be morphisms of schemes and `f : X' ⟶ X` an isomorphism with
`f ≫ p = p'`. Pullback along `f` is an exact equivalence `X.Modules ≌ X'.Modules`, and
`p_* ≅ p'_* ∘ f^*`. The higher direct images of `p` form a universal δ-functor, and so do those of
`p'` precomposed with `f^*`; the identification in degree zero extends uniquely to an isomorphism
of δ-functors `R^q p_* ≅ R^q p'_* ∘ f^*`, compatible with the connecting morphisms of every short
exact sequence. The construction only uses that `f^*` is exact and preserves injectives.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open DCAG.AlgebraicGeometry.HigherDirectImage (pushforwardDeltaFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

section Iso

variable {X X' S : Scheme.{u}} (f : X' ⟶ X) [IsIso f] (p : X ⟶ S) (p' : X' ⟶ S)
  (hbase : f ≫ p = p')

/-- For an isomorphism `f`, the unit of `f^* ⊣ f_*` is an isomorphism. -/
public instance isIso_pullbackPushforwardAdjunction_unit :
    IsIso (Scheme.Modules.pullbackPushforwardAdjunction f).unit :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit_isIso_of_L_fully_faithful

end Iso

end DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

end
