/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ResidualSpaceFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.AffineEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.FiberPower
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.ActionGroupoid
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.ActionRelationDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.DegreeFiltration
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.Strata
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.FppfCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactMonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Factoring a morphism with singleton image through a residual space

Let `f : Y ⟶ X` be a morphism of algebraic spaces over `S` whose image on points is a single
point `x` of `|X|`, with `Y` reduced, and suppose `x` is represented by a quasi-compact
monomorphism from the spectrum of a field. That monomorphism exhibits its source as a residual
space of `X` at `x`, and `f` factors through it.

## Main results

* `AlgebraicGeometry.Space.isResidualSpaceAt_fieldMorphism_of_mono`: a monomorphic field-valued
  representative of `x` is a residual space of `X` at `x`.

## Implementation notes

A residual space is the predicate `AlgebraicGeometry.Space.IsResidualSpaceAt` of Stacks 06R0
on a monomorphism, not a chosen subobject, and the identification of it with the spectrum of
the field of hypothesis (3) is `isResidualSpaceAt_fieldMorphism_of_mono`, which needs neither
half of Stacks 06QZ: the spectrum of a field is reduced, locally Noetherian and has one point,
and that point goes to `x` because the representative represents `x`. The factorization is
therefore stated through `AlgebraicGeometry.Space.fieldMorphism`, the morphism presented by
that representative.

The argument is the one of the source. A quasi-compact open subspace `V` containing `x` exists
by Stacks 04NN and Stacks 03BZ, and both `f` and the representative factor through it by
Stacks 03IE, the representative staying quasi-compact because it factors through a
monomorphism. Stacks 0BBN then puts the point in a stratum of a scheme stratification of `V`:
a reduced closed subspace of an open subspace of `V` which is a scheme. Factoring once more
through that open subspace by Stacks 03IE and through the stratum by Stacks 03JJ — this is
where reducedness of `Y` is used — leaves a morphism of a reduced algebraic space into a
representable presheaf whose image on points is one point. On a surjective étale scheme chart
of `Y` that case is Stacks 0H1M, through the canonical representative
`AlgebraicGeometry.Space.schemePointRepresentative` above the image point, which Stacks 0H2X
then compares with the given representative; the resulting factorization of the chart descends
to `Y` because the chart is locally surjective for the fppf topology by Stacks 05VM and the
range of a monomorphism of sheaves is a subsheaf.

## References

* [Stacks Project, Tag 0H1T](https://stacks.math.columbia.edu/tag/0H1T)
* [Stacks Project, Tag 06R0](https://stacks.math.columbia.edu/tag/06R0)
* [Stacks Project, Tag 0BBN](https://stacks.math.columbia.edu/tag/0BBN)
* [Stacks Project, Tag 0H1M](https://stacks.math.columbia.edu/tag/0H1M)
* [Stacks Project, Tag 0H2X](https://stacks.math.columbia.edu/tag/0H2X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Preliminaries -/

/-- The presheaf represented by the site object of a field-valued point is étale-locally
reduced, being the spectrum of a field. -/
private theorem hasEtaleLocalProperty_isReduced_yoneda_siteObject
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : FieldValuedPoint B S hS X) :
    HasEtaleLocalProperty B S hS (yoneda.obj (p.siteObject B S hS X))
      (fun W : Scheme.{u} => IsReduced W) := by
  refine hasEtaleLocalProperty_of_representable B S hS _
    (fun W : Scheme.{u} => IsReduced W) (p.siteObject B S hS X) (Iso.refl _) ?_
  change IsReduced (Spec (.of p.carrier))
  infer_instance

/-! ### The residual space at a point with a monomorphic field-valued representative -/

/-- The morphism presented by a monomorphic field-valued representative of a point `x` of an
algebraic space `X` over `S` exhibits the spectrum of its field as a residual space of `X`
at `x` in the sense of Stacks 06R0.

The spectrum of a field is reduced and locally Noetherian and has exactly one point, and that
point goes to `x` because the representative represents `x`. -/
@[stacks 0H1T "the residual space at the point is the spectrum of the field of hypothesis (3)"]
theorem isResidualSpaceAt_fieldMorphism_of_mono
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : points B S hS X)
    (p : FieldValuedPoint B S hS X) (hpx : p.class B S hS X = x)
    (hmono : Mono (fieldMorphism B S hS X p)) :
    IsResidualSpaceAt B S hS X x (fieldMorphism B S hS X p) := by
  have hsub : Subsingleton (points B S hS (yoneda.obj (p.siteObject B S hS X))) :=
    subsingleton_points_yoneda_siteObject B S hS p
  refine ⟨isAlgebraicSpace_yoneda B S hS _, hmono, ?_, ?_,
    ⟨(p.tautologicalPoint B S hS X).class B S hS (yoneda.obj (p.siteObject B S hS X))⟩,
    hsub, fun z => ?_⟩
  · exact hasEtaleLocalProperty_isReduced_yoneda_siteObject B S hS p
  · refine hasEtaleLocalProperty_of_representable B S hS _
      (fun W : Scheme.{u} => IsLocallyNoetherian W) (p.siteObject B S hS X) (Iso.refl _) ?_
    change IsLocallyNoetherian (Spec (.of p.carrier))
    infer_instance
  · rw [Subsingleton.elim z ((p.tautologicalPoint B S hS X).class B S hS
      (yoneda.obj (p.siteObject B S hS X))), pointsMap_fieldMorphism_tautologicalPoint]
    exact hpx

end AlgebraicGeometry.Space

end
