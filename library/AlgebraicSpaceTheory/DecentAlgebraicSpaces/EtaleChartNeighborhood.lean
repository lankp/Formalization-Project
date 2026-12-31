/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/EtaleChartNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# The residue field of a point of a scheme as a point of an algebraic space

Let `U` be a scheme of the site, `u` a point of `U` and `κ(u)` its residue field.  The morphism
`Spec κ(u) ⟶ U` is a monomorphism of algebraic spaces, and the point of `|U|` that it represents is
`u`.

## Main results

* `AlgebraicGeometry.Space.mono_yoneda_map_residueFieldMap`: `Spec κ(u) ⟶ U` is a monomorphism.
* `AlgebraicGeometry.Space.pointsToScheme_presheafPoint`: the point that it represents is `u`.

## References

* [Stacks Project, Tag 03E1](https://stacks.math.columbia.edu/tag/03E1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism from the spectrum of the residue field of a point `u` of a scheme `U` of the site
to `U` is a monomorphism of presheaves. -/
theorem mono_yoneda_map_residueFieldMap (U : BigFppfOver B S hS) (u : U.left.1)
    (hu : B.Contains (Spec (.of (U.left.1.residueField u)))) :
    Mono (yoneda.map (residueFieldMap B S hS U u hu)) := by
  have : Mono (residueFieldMap B S hS U u hu) :=
    Functor.mono_of_mono_map (BigFppfOver.toScheme B S hS)
      (inferInstanceAs (Mono (U.left.1.fromSpecResidueField u)))
  infer_instance

/-- The point of `|U|` represented by the spectrum of the residue field of a point `u` of a scheme
`U` is `u`. -/
theorem pointsToScheme_presheafPoint (U : BigFppfOver B S hS) (u : U.left.1)
    (hu : B.Contains (Spec (.of (U.left.1.residueField u)))) :
    pointsToScheme B S hS U (presheafPoint B S hS U u hu) = u :=
  Scheme.fromSpecResidueField_apply u _

/-- Every point of the spectrum of the residue field of `u` is mapped to the point of `|U|` given by
`u`. -/
theorem pointsMap_yoneda_map_residueFieldMap (U : BigFppfOver B S hS) (u : U.left.1)
    (hu : B.Contains (Spec (.of (U.left.1.residueField u))))
    (y : points B S hS (yoneda.obj (residueFieldObject B S hS U u hu))) :
    pointsMap B S hS _ (yoneda.map (residueFieldMap B S hS U u hu)) y =
      presheafPoint B S hS U u hu := by
  refine injective_pointsToScheme B S hS U ?_
  rw [pointsToScheme_presheafPoint, pointsToScheme_pointsMap_yoneda]
  exact Scheme.fromSpecResidueField_apply u _

end AlgebraicGeometry.Space

end
