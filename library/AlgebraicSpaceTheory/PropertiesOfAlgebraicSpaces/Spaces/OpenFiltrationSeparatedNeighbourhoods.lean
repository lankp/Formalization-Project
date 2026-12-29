/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenFiltrationSeparatedNeighbourhoods.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget

/-!
# The open filtration of a quasi-compact algebraic space by fibre degree

A quasi-compact algebraic space `X` over a scheme `S` has an affine étale surjective chart and a
decreasing chain of open subspaces `X = U₀ ⊇ U₁ ⊇ U₂ ⊇ …`, the member of index `d` being the
locus where the fibre of the chart has degree at least `d`, such that every point of `|X|`
represented by a quasi-compact morphism from the spectrum of a field lies in exactly one stratum
`Uₚ \ Uₚ₊₁`.

## Implementation notes

Membership of a point of `|X|` in the stratum `Uₚ \ Uₚ₊₁` does not depend on the subspace
structure of the stratum, so it is stated as membership in the set of points of `Uₚ` and not in
that of `Uₚ₊₁`.

Over a quasi-compact field-valued point the fibre of the chart is a finite scheme étale over the
spectrum of a field, hence finite locally free of the single rank `Module.finrank` of its algebra
of global sections. So the condition "not finite, or finite locally free of some rank `≥ d`"
holds exactly when `d` is at most that rank `N`, and the point lies in the stratum between `N`
and `N + 1`.

## References

* [Stacks Project, Tag 0BBN](https://stacks.math.columbia.edu/tag/0BBN)
* [Stacks Project, Tag 086T](https://stacks.math.columbia.edu/tag/086T)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03FZ](https://stacks.math.columbia.edu/tag/03FZ)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 0467](https://stacks.math.columbia.edu/tag/0467)
* [Stacks Project, Tag 0468](https://stacks.math.columbia.edu/tag/0468)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/- Instance search for pullbacks of presheaves on `BigFppfOver B S hS` times out under
Lean v4.35.0: supply them directly. -/
local instance (priority := high) hasLimit_cospan_presheaf_OpenFiltrationSeparatedNeighbourhoods
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ H) (g : G ⟶ H) :
    HasLimit (cospan f g) :=
  @HasLimitsOfShape.has_limit _ _ _ _ functorCategoryHasLimitsOfShape _

/-! ### Factoring a field-valued point through an arbitrary open subspace -/

/-- An open subspace of an algebraic space over `S` is the open subspace cut out by its own set
of points. -/
theorem eq_openSubspaceOfPoints_range_pointsMap
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (G : Subfunctor X) (hG : IsOpenSubspace B S hS G) :
    G = openSubspaceOfPoints B S hS X (Set.range (pointsMap B S hS G.toFunctor G.ι)) := by
  have hopen : IsOpen (Set.range (pointsMap B S hS G.toFunctor G.ι)) :=
    isOpen_range_pointsMap_of_isOpenImmersion B S hS G.ι hG.2
  have hcut := isOpenSubspace_openSubspaceOfPoints B S hS hX
    (Set.range (pointsMap B S hS G.toFunctor G.ι)) hopen
  have hrange := range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X)
    (Set.range (pointsMap B S hS G.toFunctor G.ι))
  exact le_antisymm (le_of_range_pointsMap_ι_subset B S hS hcut hrange.ge)
    (le_of_range_pointsMap_ι_subset B S hS hG hrange.le)

end AlgebraicGeometry.Space

end
