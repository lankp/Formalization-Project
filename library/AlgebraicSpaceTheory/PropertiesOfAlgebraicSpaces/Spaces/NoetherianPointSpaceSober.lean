/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianPointSpaceSober.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.Topology.Noetherian.Image
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedSchematicLocus

/-!
# The point space of a Noetherian algebraic space is sober and Noetherian

Tag 04ZG says that the space of points of a Noetherian algebraic space over a scheme `S` is a
sober Noetherian topological space.

Noetherianity of an algebraic space is quasi-compactness together with quasi-separatedness
and local Noetherianity, so the two conclusions come from two different pieces of the
hypothesis.  Sobriety uses only quasi-separatedness: a quasi-separated algebraic space is
Zariski locally quasi-separated by Tag 03JX, `(η) ⇒ (ζ)`, hence has sober point space by
Tag 06NJ.  Noetherianity uses quasi-compactness and local Noetherianity, and is Tag 04ZF (2).

## Main results

* `AlgebraicGeometry.Space.stacksSober_points_of_isNoetherian` and
  `AlgebraicGeometry.Space.noetherianSpace_points_of_isNoetherian` are the two halves of
  Tag 04ZG, and `AlgebraicGeometry.Space.stacksSober_and_noetherianSpace_points_of_isNoetherian`
  is their conjunction.

## Implementation notes

Sobriety is `IsSoberSpace` of Definition 004X, existence together with uniqueness of generic
points, as in Tag 06NJ; Noetherianity of a topological space is Mathlib's
`TopologicalSpace.NoetherianSpace`.  The topology on the space of points is
`AlgebraicGeometry.Space.pointTopology`, installed as a local instance as elsewhere in this
directory.

Quasi-separatedness in `AlgebraicGeometry.Space.IsNoetherian` is the absolute notion of
Tag 03BS, part (3), which is the form Tag 03JX, `(η) ⇒ (ζ)` takes as input; its conclusion is
the absolute Zariski local quasi-separatedness of Tag 03BS, part (4), which Tag 03W7, `(2) ⇒
(1)` converts to the relative notion of Tag 02X5 that Tag 06NJ is stated for.  The
containment `hZ` of the terminal scheme in the site is required throughout, since the
absolute notions are phrased on the slice over it.

## References

* [Stacks Project, Tag 04ZG](https://stacks.math.columbia.edu/tag/04ZG)
* [Stacks Project, Tag 04ZF](https://stacks.math.columbia.edu/tag/04ZF)
* [Stacks Project, Tag 03EA](https://stacks.math.columbia.edu/tag/03EA)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03W7](https://stacks.math.columbia.edu/tag/03W7)
* [Stacks Project, Tag 06NJ](https://stacks.math.columbia.edu/tag/06NJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (hZ : B.Contains (⊤_ Scheme.{u})) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 04ZG, Noetherianity.** The space of points of a Noetherian algebraic space over
`S` is a Noetherian topological space.

Only quasi-compactness and local Noetherianity are used, which is Tag 04ZF (2). -/
@[stacks 04ZG "Noetherianity"]
theorem noetherianSpace_points_of_isNoetherian (hF : IsAlgebraicSpace B S hS F)
    (hN : IsNoetherian B S hS hZ F) : NoetherianSpace (points B S hS F) :=
  noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS _ hF hN.1 hN.2.2

end AlgebraicGeometry.Space

end
