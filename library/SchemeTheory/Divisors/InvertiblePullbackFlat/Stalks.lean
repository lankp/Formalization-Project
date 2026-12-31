/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/Stalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.PropertiesOfSchemes.Normal

/-!
# Local rings along a flat morphism of normal schemes

A stalk of a normal scheme is integrally closed, and the map of local rings induced by a flat
morphism of schemes is faithfully flat.

## Main results

* `AlgebraicGeometry.IsNormal.instIsIntegrallyClosedStalk`: the local rings of a normal scheme are
  integrally closed
* `AlgebraicGeometry.Flat.faithfullyFlat_stalkMap`: a flat morphism of schemes induces a faithfully
  flat map on local rings: the map is flat, and a map of local rings induced by a morphism of
  schemes is local

## References

* [Stacks Project, Tag 0BD7](https://stacks.math.columbia.edu/tag/0BD7)
* [Stacks Project, Tag 033I](https://stacks.math.columbia.edu/tag/033I)
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The local rings of a normal scheme are integrally closed. -/
instance IsNormal.instIsIntegrallyClosedStalk {X : Scheme.{u}} [IsNormal X] (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) :=
  IsNormal.stalk_normal x

/-- A flat morphism of schemes induces a faithfully flat map on local rings: the map is flat,
and a map of local rings induced by a morphism of schemes is local. -/
theorem Flat.faithfullyFlat_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    (f.stalkMap x).hom.FaithfullyFlat := by
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    AlgebraicGeometry.Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end AlgebraicGeometry

end
