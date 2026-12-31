/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulesGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeFromGlobalGenerators
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianRelations
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelianEssentiallySmall
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable

/-!
# Global sections and injective modules on the small étale site of an algebraic space

## Main results

* `AlgebraicGeometry.Space.hasGlobalSectionsFunctor_smallEtale`: sheaves of abelian groups on the
  small étale site have a functor of global sections.
* `AlgebraicGeometry.Space.enoughInjectives_modules`: there are enough injective $𝒪_F$-modules.
* `AlgebraicGeometry.Space.preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf`: global
  sections of $𝒪_F$-modules preserve finite limits.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

-- The instances of `DCAG.Cohomology.SiteModules` are tried first; their universes do not fit.
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Sheaves of abelian groups on the small étale site of a presheaf $F$ have a functor of global
sections. -/
instance hasGlobalSectionsFunctor_smallEtale :
    HasGlobalSectionsFunctor (SmallEtale.topology B S hS F) AddCommGrpCat.{u} := by
  have : HasLimitsOfShape (SmallEtale B S hS F)ᵒᵖ AddCommGrpCat.{u} :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  infer_instance

/-- There are enough injective $𝒪_F$-modules on the small étale site of an algebraic space $F$. -/
theorem enoughInjectives_modules (hF : IsAlgebraicSpace B S hS F) :
    EnoughInjectives (Modules.{u, u} B S hS F hF) := by
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS F)
    infer_instance
  have : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS F hF) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  infer_instance

/-- Global sections of $𝒪_F$-modules on the small étale site of an algebraic space $F$ preserve
finite limits. -/
theorem preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf
    (hF : IsAlgebraicSpace B S hS F) :
    PreservesFiniteLimits (DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))) :=
  DCAG.Cohomology.SiteModules.preservesFiniteLimits_globalSectionsFunctor_ringUniverse _

end AlgebraicGeometry.Space

end
