/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/InverseImageStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import SchemeTheory.MorphismsOfSchemes.Affine.Over

/-!
# The inverse-image structure sheaf of a morphism of schemes

Let `f : X ⟶ Y` be a morphism of schemes.  The inverse image `f⁻¹𝒪_Y` of the structure sheaf of
the target is a sheaf of commutative rings on `X`, with the homomorphism `f⁻¹𝒪_Y ⟶ 𝒪_X` that `f`
determines, `AlgebraicGeometry.inverseImageStructureMap`.

This is the ring sheaf through which a *relative* condition on an `𝒪_X`-module is expressed: an
`𝒪_X`-module read as an `f⁻¹𝒪_Y`-module.  Relative pseudo-coherence, relative perfectness and
relative Tor dimension are conditions of this kind.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.inverseImageStructureSheaf` is `f⁻¹𝒪_Y`, a sheaf of commutative
  rings on `X`.

## Implementation notes

`f⁻¹𝒪_Y` is Mathlib's `TopCat.Sheaf.pullback`, the left adjoint of `TopCat.Sheaf.pushforward`,
so the sheaf condition comes for free as the second component of the sheaf object and there is no
sheafification argument here.  It is an `abbrev` rather than a `def` because the structure map
`AlgebraicGeometry.inverseImageStructureMap` is stated for `TopCat.Sheaf.pullback`, and the two are
to be interchangeable.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse image `f⁻¹𝒪_Y` of the structure sheaf of the target of a morphism of schemes
`f : X ⟶ Y`, a sheaf of commutative rings on `X`. -/
abbrev inverseImageStructureSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj Y.sheaf

end AlgebraicGeometry.Scheme.Hom

end
