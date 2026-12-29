/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf of relative differentials of a morphism of schemes

For a morphism of schemes `f : X ⟶ S`, the sheaf of relative differentials is the module
representing derivations of the structure sheaf of `X` relative to the inverse image of the
structure sheaf of `S`, together with its universal derivation.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.relativeDifferentials` is the sheaf of relative differentials
  of a morphism of schemes.
* `AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation` is its universal relative
  derivation.

## Implementation notes

The structural map of a morphism of schemes is `AlgebraicGeometry.inverseImageStructureMap`,
and the representing module and its universal derivation are the sheaf-theoretic
constructions for that map. So these are definitions rather than constructions: all the
content is in the representability of the derivations functor.

## References

* [Stacks Project, Tag 01US](https://stacks.math.columbia.edu/tag/01US)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The sheaf of relative differentials of a morphism of schemes, formed over the inverse
image of the structure sheaf of the base. -/
noncomputable def relativeDifferentials {X S : Scheme.{u}} (f : X ⟶ S) : X.Modules :=
  SheafOfModules.moduleOfDifferentials (inverseImageStructureMap f)

/-- The universal relative derivation of the structure sheaf of the source of a morphism of
schemes into its sheaf of relative differentials. -/
@[ega "IV 16.5.3"]
noncomputable def universalRelativeDerivation {X S : Scheme.{u}} (f : X ⟶ S) :
    SheafOfModules.SheafDerivation (inverseImageStructureMap f) (relativeDifferentials f) :=
  SheafOfModules.universalDerivation (inverseImageStructureMap f)

end AlgebraicGeometry.Scheme.Hom
