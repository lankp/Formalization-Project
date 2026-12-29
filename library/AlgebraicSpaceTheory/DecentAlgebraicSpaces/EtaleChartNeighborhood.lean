/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/EtaleChartNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Preliminaries.Tags.StacksAttribute

/-!
# Recognizing an étale chart as an elementary étale neighborhood

Let `c : U ⟶ F` be an étale chart of an algebraic space and let `t` be a field-valued point of
the representable presheaf of `U` whose composite with `c` is a monomorphism. Then `U`, pointed
at the scheme point underlying `t`, is an elementary étale neighborhood of the point of `F`
represented by `t`: the residue-field point at that scheme point represents the same point of
`U`, and does so monomorphically, so the two field-valued points differ by an isomorphism of
field spectra and the composite of the residue-field point with `c` inherits the monomorphy.

## Main results

* `AlgebraicGeometry.Space.pointsToScheme_presheafPoint`: the scheme point underlying the
  point of a representable presheaf given by a point of the representing scheme is that point.
* `AlgebraicGeometry.Space.mono_yoneda_map_residueFieldMap`: the residue-field point of a
  scheme of the site is a monomorphism into the represented presheaf.

## References

* [Stacks Project, Tag 0BGU](https://stacks.math.columbia.edu/tag/0BGU)
* [Stacks Project, Tag 03E1](https://stacks.math.columbia.edu/tag/03E1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The residue-field point of a scheme of the site -/

/-- The canonical morphism from the residue-field point of a scheme of the site into that
scheme is a monomorphism of presheaves: it is one on underlying schemes, the inclusion of the
site is faithful, and Yoneda preserves monomorphisms. -/
theorem mono_yoneda_map_residueFieldMap (U : BigFppfOver B S hS) (u : U.left.1)
    (hu : B.Contains (Spec (.of (U.left.1.residueField u)))) :
    Mono (yoneda.map (residueFieldMap B S hS U u hu)) := by
  have hscheme : Mono ((BigFppfOver.toScheme B S hS).map (residueFieldMap B S hS U u hu)) := by
    change Mono (U.left.1.fromSpecResidueField u)
    infer_instance
  have : Mono (residueFieldMap B S hS U u hu) :=
    Functor.mono_of_mono_map (BigFppfOver.toScheme B S hS) hscheme
  exact inferInstanceAs (Mono (yoneda.map _))

/-- The scheme point underlying the point of a represented presheaf attached to a point of the
representing scheme is that point. -/
theorem pointsToScheme_presheafPoint (U : BigFppfOver B S hS) (u : U.left.1)
    (hu : B.Contains (Spec (.of (U.left.1.residueField u)))) :
    pointsToScheme B S hS U (presheafPoint B S hS U u hu) = u := by
  change U.left.1.fromSpecResidueField u (IsLocalRing.closedPoint _) = u
  exact Scheme.fromSpecResidueField_apply u _

end AlgebraicGeometry.Space

end
