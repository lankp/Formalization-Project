/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricallyConnected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Preliminaries.SetTheory.Pullback
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.PointsRelocalized
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import SchemeTheory.Varieties.Geometrically.ConnectedAffine
public import SchemeTheory.Varieties.Geometrically.IrreducibleGaloisAction
public import Preliminaries.SitesAndSheaves.Localization.Relocalize
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected

/-!
# Geometrically connected algebraic spaces

An algebraic space over a field `k` can be connected and become disconnected after extending
the ground field. It is *geometrically connected* when this does not happen: when the base
change `X_{k'}` is connected for every field extension `k'/k`.

An algebraic space over `k` is a presheaf on the big fppf site over `Spec k`, and its base
change along a field extension is restriction along the induced morphism of spectra, so
geometric connectedness is a condition on the point sets of Tag 03BU with the topology of
Tag 03BX, which here is the explicit topology
`AlgebraicGeometry.Space.pointTopology`. The field extensions range over those whose spectra
are objects of the chosen big fppf site, which is where the base change is defined.

For a Galois extension `K/k` the opposite group of `k`-algebra automorphisms of `K` acts on
`Spec K` over `Spec k`, and hence on the base change `X_K` viewed again as a presheaf over
`k`. The action changes only the `K`-coordinate of a section, so it is constructed here from a
general twisting construction: an endomorphism `t` of the base with `t ≫ f = f` twists the
unit of the relocalization adjunction into an endomorphism of `j_! j^{-1} X`.

## Main definitions

* `CategoryTheory.OverShriek.relocalizeTwist` is the endomorphism of `j_! j^{-1} X` attached
  to an endomorphism of the base over `U`.
* `CategoryTheory.OverShriek.relocalizeRestrictCounit` is the canonical morphism
  `j_! j^{-1} X ⟶ X`, and `CategoryTheory.OverShriek.toYonedaMkId` the morphism from a
  presheaf to the representable presheaf of the slice's terminal object.
* `AlgebraicGeometry.Space.fieldExtensionMap` is the morphism `Spec K ⟶ Spec k` of the
  chosen big fppf site induced by a field extension `K/k`.
* `AlgebraicGeometry.Space.siteMapAlgAut` is the automorphism of the site object `Spec K`
  attached to a `k`-algebra automorphism of `K`.
* `AlgebraicGeometry.Space.galoisActionOnBaseChange` is the action of the opposite
  automorphism group on the base change of a presheaf, viewed over `k`.

## Implementation notes

The topology used throughout is `AlgebraicGeometry.Space.pointTopology`, which is defined for
an arbitrary presheaf and is the topology of Tag 03BX on an algebraic space
(`AlgebraicGeometry.Space.PointTopologyFamily.topology_eq`). Consequently the definition of
geometric connectedness, and the transfer of connectedness along an isomorphism of presheaves,
need no algebraicity hypothesis; only the surjectivity of an étale atlas on points does.

A section of `j_! j^{-1} X` over a `k`-scheme `W` is a factorization `ψ : W ⟶ Spec K` of the
structure morphism of `W` together with a section of `X` over `(W, ψ ≫ f)`. The twist composes
`ψ` with the automorphism and leaves the section untouched; the statement of the second
component is heterogeneous because its type is indexed by the first.

The same description makes the base change of `X` to `K`, viewed again over `k`, the product
of `X` with `Spec K`: the factorization is a `K`-point of `W` and the section is a section of
`X`. That is `CategoryTheory.OverShriek.isPullback_relocalizeRestrictCounit`, stated over any
presheaf with subsingleton sections, and it is what reduces Tag 0A12 to Tag 0A11.

`AlgebraicGeometry.Space.relocalizedPointsHomeo` repeats, for the point topologies, the
bijection of `AlgebraicGeometry.Space.relocalizedPointsEquiv`. It is constructed from the
uniqueness in Tag 03BX as an inducing bijection, so that its underlying map is the transport
of field-valued points itself; that is what lets the map `|X_K| → |X|` of
`AlgebraicGeometry.Space.pointsOfRelocalizeRestrict` be identified with a projection from a
product.

## References

* [Stacks Project, Tag 0A0Z](https://stacks.math.columbia.edu/tag/0A0Z)
* [Stacks Project, Tag 0A10](https://stacks.math.columbia.edu/tag/0A10)
* [Stacks Project, Tag 0A11](https://stacks.math.columbia.edu/tag/0A11)
* [Stacks Project, Tag 0A12](https://stacks.math.columbia.edu/tag/0A12)
* [Stacks Project, Tag 0A13](https://stacks.math.columbia.edu/tag/0A13)
* [Stacks Project, Tag 0A14](https://stacks.math.columbia.edu/tag/0A14)
* [Stacks Project, Tag 0378](https://stacks.math.columbia.edu/tag/0378)
* [Stacks Project, Tag 037U](https://stacks.math.columbia.edu/tag/037U)
* [Stacks Project, Tag 0386](https://stacks.math.columbia.edu/tag/0386)
* [Stacks Project, Tag 06DN](https://stacks.math.columbia.edu/tag/06DN)
-/

@[expose] public section

open CategoryTheory Cardinal Opposite
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

universe w v u

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U) (X : (Over U)ᵒᵖ ⥤ Type v)

/-! ### The lower-shriek extension of a restriction as a product -/

/-- A morphism of the slice over `U` with target the identity of `U` is determined by its
source: the representable presheaf of the terminal object of the slice takes subsingleton
values. -/
theorem subsingleton_yoneda_obj_mkId {U : C} (W : (Over U)ᵒᵖ) :
    Subsingleton ((yoneda.obj (Over.mk (𝟙 U))).obj W) :=
  ⟨fun a b ↦ Over.OverMorphism.ext (by
    have ha : a.left = (Opposite.unop W).hom := by simpa using Over.w a
    have hb : b.left = (Opposite.unop W).hom := by simpa using Over.w b
    rw [ha, hb])⟩

/-- The morphism from any presheaf on the slice over `U` to the representable presheaf of the
slice's terminal object. -/
def toYonedaMkId {U : C} (Y : (Over U)ᵒᵖ ⥤ Type v) : Y ⟶ yoneda.obj (Over.mk (𝟙 U)) where
  app W := ↾fun _ ↦ Over.homMk (Opposite.unop W).hom (by simp)
  naturality _ W' _ := by
    ext x
    exact (subsingleton_yoneda_obj_mkId W').elim _ _

end CategoryTheory.OverShriek

end
