/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposRingUniverse
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The direct image of modules along a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`.  This file defines the direct image of
sheaves of sets, of the structure sheaf and of modules on the small étale sites.  The direct image
of a module is a module over `f_*𝒪_X`, and over `𝒪_Y` through a morphism `𝒪_Y ⟶ f_*𝒪_X`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDirectImage`: the direct image of sheaves of sets.
* `AlgebraicGeometry.Space.structureRingSheafDirectImage`: the sheaf of rings `f_*𝒪_X`.
* `AlgebraicGeometry.Space.moduleDirectImage`: the direct image of `𝒪_X`-modules, over `f_*𝒪_X`.
* `AlgebraicGeometry.Space.modulePushforwardOfStructureMap`: the direct image of `𝒪_X`-modules, over
  `𝒪_Y`.

## Implementation notes

The modules have sections in the universe of the schemes, since the direct image of a module is
built from the direct image of its sheaf of sets.

## References

* [Stacks Project, Tag 03D1](https://stacks.math.columbia.edu/tag/03D1)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Restriction of sheaves of sets from the spaces-étale site to the small étale site. -/
noncomputable abbrev smallEtaleComparisonRestriction (X : AlgebraicSpaces B S hS) :
    Sheaf (SpacesEtale.topology B S hS X) (Type u) ⥤
      Sheaf (SmallEtale.topology B S hS X.1) (Type u) :=
  (comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
    (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)

/-- The direct image of sheaves of sets along `f : X ⟶ Y` on the small étale sites. -/
noncomputable def smallEtaleDirectImage (f : X ⟶ Y) :
    Sheaf (SmallEtale.topology B S hS X.1) (Type u) ⥤
      Sheaf (SmallEtale.topology B S hS Y.1) (Type u) :=
  (smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse ⋙
    (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
    smallEtaleComparisonRestriction B S hS Y

/-- The direct image of sheaves of sets preserves finite products. -/
instance smallEtaleDirectImage_preservesFiniteProducts (f : X ⟶ Y) :
    PreservesFiniteProducts (smallEtaleDirectImage B S hS f) := by
  have : PreservesFiniteProducts
      (smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse := inferInstance
  have : PreservesFiniteProducts (smallEtaleComparisonRestriction B S hS Y) := inferInstance
  unfold smallEtaleDirectImage
  infer_instance

/-- The direct image `f_*𝒪_X` of the structure sheaf, as a sheaf of rings on the small étale site of
`Y`. -/
noncomputable abbrev structureRingSheafDirectImage (f : X ⟶ Y) :=
  pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y.1)
    (smallEtaleDirectImage B S hS f)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

/-- The direct image of `𝒪_X`-modules along `f : X ⟶ Y`, as modules over `f_*𝒪_X`. -/
noncomputable def moduleDirectImage (f : X ⟶ Y) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ SheafOfModules.{u} (structureRingSheafDirectImage B S hS f) :=
  pullbackModuleFunctor (SmallEtale.topology B S hS Y.1) (smallEtaleDirectImage B S hS f)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

/-- The direct image of `𝒪_X`-modules along `f : X ⟶ Y`, as `𝒪_Y`-modules through a morphism `fSharp
: 𝒪_Y ⟶ f_*𝒪_X`. See also [SGA, 4 IV 13.2.1]. -/
noncomputable def modulePushforwardOfStructureMap (f : X ⟶ Y)
    (fSharp : (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) ⟶
      structureRingSheafDirectImage B S hS f) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2 :=
  moduleDirectImage B S hS f ⋙ SheafOfModules.restrictScalars fSharp

end AlgebraicGeometry.Space

end
