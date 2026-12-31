/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Sheafification of rings on the small étale site of an algebraic space

Presheaves of commutative rings on the small étale site of an algebraic space have a sheafification.

## References

* [Stacks Project, Tag 0EN3](https://stacks.math.columbia.edu/tag/0EN3)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Presheaves of commutative rings on the small étale ringed site of `F` have a sheafification.
Instance search finds this only for the topology `SmallEtale.topology`, to which the topology of the
ringed site unfolds. -/
instance instHasWeakSheafifySmallEtaleRingedSiteCommRingCat (hF : IsAlgebraicSpace B S hS F) :
    HasWeakSheafify (smallEtaleRingedSite B S hS F hF).J CommRingCat.{u} :=
  inferInstanceAs (HasWeakSheafify (SmallEtale.topology B S hS F) CommRingCat.{u})

end AlgebraicGeometry.Space

end
