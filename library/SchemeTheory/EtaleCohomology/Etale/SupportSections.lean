/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/SupportSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Restrict
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The zero locus and the support of a section on the small étale site

Let `B` be a big étale site containing a scheme `S` and let `F` be an abelian sheaf on the
small étale site of `S` inside `B`. A section of `F` over an object `U` of that site has a
largest Zariski open subset of `U` on which it restricts to zero, and the *support* of the
section is the complement of that open. Vanishing of the pullback of the section along an
arbitrary morphism of the small étale site is detected by the set-theoretic image of that
morphism lying in the zero locus; in particular the zero locus is the union of the images of
all the arrows along which the section dies.

## Implementation notes

The zero locus is defined as the supremum of the Zariski opens of `U` which are the images of
open immersions of the small étale site along which the section vanishes.

Representing a Zariski open of an object of the small étale site as an object of that site
requires the size cutoff of `B`, since an open subscheme of a scheme below the cutoff is again
below it.

## References

* [Stacks Project, Tag 04FS](https://stacks.math.columbia.edu/tag/04FS)
* [Stacks Project, Tag 04FR](https://stacks.math.columbia.edu/tag/04FR)
* [Stacks Project, Tag 04FT](https://stacks.math.columbia.edu/tag/04FT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every morphism of the small étale site is étale as a morphism of schemes. -/
public theorem etale_toScheme_map {U V : SmallEtale B S hS} (f : U ⟶ V) :
    Etale ((SmallEtale.toScheme B S hS).map f) := by
  have : Etale ((SmallEtale.toScheme B S hS).map f ≫ B.inclusion.map V.obj.hom) := by
    rw [SmallEtale.toScheme_map_comp]
    exact U.property
  exact Etale.of_comp _ (B.inclusion.map V.obj.hom)

end AlgebraicGeometry.SmallEtale

end
