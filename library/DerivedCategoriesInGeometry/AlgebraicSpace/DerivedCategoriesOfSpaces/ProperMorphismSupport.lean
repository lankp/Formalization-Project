/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ProperMorphismSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubsetsOfProperSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperModuleSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Supports along a proper morphism of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.hasProperSupport_of_isProper`: for `f : X ⟶ Y` proper, an abelian sheaf
  on `X` with closed support has support proper over `Y`.
* `AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_isProper`: this holds for a module of finite
  type.

## References

* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZI](https://stacks.math.columbia.edu/tag/0CZI)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v m

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Presheaves

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : X ⟶ Y` be proper. An abelian sheaf on the small étale site of `X` with closed support
has support proper over `Y`. -/
theorem hasProperSupport_of_isProper (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hproper : IsProper B S hS f)
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (hF : IsClosed (supportOfSheaf B S hS X F)) :
    HasProperSupport B S hS hX hY f hf F :=
  ⟨hF, isProperOver_of_isProper B S hS hX hY f hf hproper _ hF⟩

/-- Let `f : X ⟶ Y` be proper. A module of finite type on `X` has support proper over `Y`. -/
theorem hasProperSupport_toSheaf_of_isProper (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hproper : IsProper B S hS f) (F : Modules.{u, m} B S hS X hX)
    [SheafOfModules.IsFiniteTypeOnSite F] :
    HasProperSupport B S hS hX hY f hf ((SheafOfModules.toSheaf _).obj F) :=
  hasProperSupport_of_isProper B S hS hX hY f hf hproper _
    (isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X hX F)

end Presheaves

end AlgebraicGeometry.Space

end
