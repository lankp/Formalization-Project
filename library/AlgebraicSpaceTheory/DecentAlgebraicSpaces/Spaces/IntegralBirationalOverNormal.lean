/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralBirationalOverNormal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Normalization.BirationalIsIso
public import SchemeTheory.PropertiesOfSchemes.Normal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalGenericStalk
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.SchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.ChartFactorization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleSourceDecency
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocus
public import Preliminaries.Topology.Irreducible.GenericPoints

/-!
# Integral birational morphisms onto normal algebraic spaces

An integral birational morphism from a reduced algebraic space to a normal algebraic space is
an isomorphism, provided both spaces are decent with finitely many irreducible components.

The proof is the étale localization of the corresponding statement for schemes. Choosing an
affine étale chart `V → Y` of the target, the base change `U = X ×_Y V` is a scheme because
an integral morphism is representable, and Stacks 0B4D makes `U → V` again birational with
`U` and `V` decent and of finitely many irreducible components. Stacks 0357 splits the normal
affine scheme `V` into integral pieces, over each of which the reduced source becomes integral
because birationality carries the unique generic point across; Stacks 0AB1 then applies. Since
being an isomorphism is a local condition on a jointly locally surjective family of charts,
this suffices.

## Implementation notes

Reducedness of the source and normality of the target are étale-local properties of schemes in
the sense of `AlgebraicGeometry.Space.HasEtaleLocalProperty`, and the finiteness hypotheses are
about `AlgebraicGeometry.Space.points` with `AlgebraicGeometry.Space.pointTopology`.

The scheme-level input `AlgebraicGeometry.isIso_of_isIntegralHom_of_isBirational_of_isNormal`
(Stacks 0AB1) asks for *integral* source and target, whereas the hypotheses here only give a
reduced source and a normal target. The gap is bridged by
`AlgebraicGeometry.isIso_of_isReduced_of_isBirational_of_isNormal`, which decomposes the normal
target with Stacks 0357 and checks the isomorphism property Zariski-locally over each integral
summand; this is the formal counterpart of the source's "thus we may assume `V` is integral".

Birationality of the chart base change is produced by Stacks 0B4D for the *chosen* categorical
pullback, while the integrality hypothesis represents that pullback by an object of the site.
`AlgebraicGeometry.isBirational_toScheme_map_of_yonedaIso` transports birationality along the
comparison isomorphism and down to the underlying morphism of schemes.

## References

* [Stacks Project, Tag 0B4E](https://stacks.math.columbia.edu/tag/0B4E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Transporting birationality to the underlying morphism of schemes -/

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site times out at the default
/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
instance hasPullbacks_presheaf_IntegralBirationalOverNormal
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Shortcut for pullbacks of presheaves on the big fppf site. -/
instance (priority := high) hasPullback_presheaf_IntegralBirationalOverNormal
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end AlgebraicGeometry

end
