/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfToposHom

/-!
# The derived inverse image of modules along a morphism of algebraic spaces

A morphism `f : X ⟶ Y` of algebraic spaces gives a morphism of small étale ringed topoi (Stacks
03G8). Its derived inverse image (Stacks 06YY) is the functor `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullback`: the functor `Lf^*`.
* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison`: the morphism `Lf^* ⟶ f^*`.

## Implementation notes

The structure sheaf is `ringedToposStructureRingSheaf`, that of the ringed topos.  It equals
`structureRingSheaf` by definition, but instances are found only for this form.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The structure sheaf of rings of the small étale ringed topos of an algebraic space. -/
abbrev ringedToposStructureRingSheaf (X : AlgebraicSpaces B S hS) :
    Sheaf (SmallEtale.topology B S hS X.1) RingCat.{u} :=
  DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O

variable {X Y : AlgebraicSpaces B S hS}

/-- The functor from the homotopy category of `𝒪_Y`-modules to `D(𝒪_X)` given by the inverse image
in each degree. Its left derived functor is `Lf^*`. -/
abbrev smallEtaleModulePullbackOnHomotopy (f : X ⟶ Y) :
    HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
        (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The quasi-isomorphisms of complexes of `𝒪_Y`-modules. -/
abbrev smallEtaleModuleQuasiIso (Y : AlgebraicSpaces B S hS) :
    MorphismProperty
      (HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
        (ComplexShape.up ℤ)) :=
  HomotopyCategory.quasiIso (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
    (ComplexShape.up ℤ)

/-- The derived inverse image `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` along a morphism of algebraic spaces (Stacks
06YY). -/
abbrev smallEtaleDerivedModulePullback (f : X ⟶ Y)
    [(smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y)] :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  derivedPullback (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The canonical morphism `Lf^* ⟶ f^*` for a morphism of algebraic spaces. -/
abbrev smallEtaleDerivedModulePullbackComparison (f : X ⟶ Y)
    [(smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y)] :
    DerivedCategory.Qh ⋙ smallEtaleDerivedModulePullback B S hS f ⟶
      smallEtaleModulePullbackOnHomotopy B S hS f :=
  derivedPullbackComparison (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

end AlgebraicGeometry.Space

end
