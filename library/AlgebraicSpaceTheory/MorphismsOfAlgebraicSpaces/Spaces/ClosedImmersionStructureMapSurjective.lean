/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionStructureSharpInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp

/-!
# The structure map of a closed immersion is surjective

## Main results

* `AlgebraicGeometry.Space.isLocallySurjective_structureSharpSet`,
  `AlgebraicGeometry.Space.epi_structureSharpSet`: as a map of sheaves of sets, the structure map of
  a closed immersion is locally surjective and an epimorphism.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The structure map of a closed immersion is locally surjective as a map of sheaves of sets. -/
theorem isLocallySurjective_structureSharpSet (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) :
    Sheaf.IsLocallySurjective (structureSharpSet B S hS f) :=
  have := isLocallySurjective_structureSharp B S hS f hf
  { imageSieve_mem := fun {_V} y ↦
      Presheaf.imageSieve_mem (SmallEtale.topology B S hS Y.1)
        (structureSharp B S hS f).hom y }

/-- The structure map of a closed immersion is an epimorphism of sheaves of sets. -/
theorem epi_structureSharpSet (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f.hom) :
    Epi (structureSharpSet B S hS f) :=
  have := isLocallySurjective_structureSharpSet B S hS f hf
  inferInstance

end AlgebraicGeometry.Space

end
