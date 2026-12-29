/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedPushforwardPullbackTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedFunctorAmplitudeUnbounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardDirectSums
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import Preliminaries.CohomologyOnSites.DerivedTensor.SheafTensorColimits
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsTriangulatedSubcategory
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorCounitDevissage
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Devissage.IsoLocusOfNatTrans

public import Preliminaries.MoreOnAlgebra.Devissage.CompactGeneratedNatTransLocallySmall
/-!
# `Rf_*Lf^*E = E ⊗^L f_*𝒪_X` for an affine morphism to an affine algebraic space

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces with `Y` affine. For `E` in
`D_QCoh(𝒪_Y)` the canonical map `E ⊗^L Rf_*𝒪_X ⟶ Rf_*Lf^*E` is an isomorphism. Both sides are
exact functors of `E` commuting with direct sums, `𝒪_Y[0]` is a compact generator of
`D_QCoh(𝒪_Y)`, and the map is invertible at every shift of `𝒪_Y[0]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_modules_ringUniverse
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- `𝒪_Y[0]⟦n⟧` is the structure sheaf placed in degree `-n`. -/
def structureDerivedShiftIso (Y : AlgebraicSpaces B S hS) (n : ℤ) :
    (structureDerived Y)⟦n⟧ ≅ DerivedCategory.Q.obj
      (DCAG.SheafOfModules.singleUnitComplex (smallEtaleRingedTopos B S hS Y).O (-n)) :=
  ((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by omega)).app _ ≪≫
    (DerivedCategory.singleFunctorIsoCompQ _ (-n)).app _

/-- An affine morphism of algebraic spaces is quasi-compact. -/
theorem isQuasiCompact_of_isAffineHom_hom (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom) :
    IsQuasiCompact B S hS f.hom :=
  isQuasiCompact_of_isAffineHom' B S hS f.hom X.2 Y.2 hf

/-- An affine morphism of algebraic spaces is quasi-separated. -/
theorem isQuasiSeparated_of_isAffineHom_hom (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom) :
    IsQuasiSeparated B S hS f.hom :=
  isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isAffineHom B S hS f.hom X.2 Y.2 hf)

end AlgebraicGeometry.Space

end
