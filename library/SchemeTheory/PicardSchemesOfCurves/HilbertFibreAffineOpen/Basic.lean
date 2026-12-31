/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HilbertFibreAffineOpen/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeGroupSchemeQuotient
public import SchemeTheory.ConstructionsOfSchemes.NestedCocycleTail.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne
public import SchemeTheory.PropertiesOfSchemes.AmpleAffineAvoidance.AmpleFiniteSet
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.ProjImmersion
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion

/-!
# Affine opens containing finite subsets of fibres

If a scheme `X` carries an ample invertible sheaf, then every finite subset of a fibre of a morphism
`f : X ⟶ S` lies in an affine open of `X`. This is the condition under which the Hilbert functor of
finite subschemes of degree `d` of `X` over `S` is representable.

## Main results

* `DCAG.HilbertFibreAffineOpen.hasAffineFinitePointsInFibres_of_isAmple` and
  `DCAG.HilbertFibreAffineOpen.hasAffineFinitePointsInFibres_of_modulesIsAmple`, for the two
  definitions of an ample sheaf.

## References

* [Stacks Project, Tag 0B9B](https://stacks.math.columbia.edu/tag/0B9B)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.HilbertFibreAffineOpen

variable {X S : Scheme.{u}}

/-- If `X` carries an ample invertible sheaf, then every finite subset of a fibre of a morphism
`f : X ⟶ S` lies in an affine open of `X`. -/
@[stacks 0B9B "case (5), an ample invertible sheaf on the source"]
theorem hasAffineFinitePointsInFibres_of_isAmple (f : X ⟶ S) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (hL : DCAG.Ample.IsAmple X L) :
    HasAffineFinitePointsInFibres f := fun _ _ hE _ ↦
  DCAG.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample L hL hE

/-- If `X` carries an invertible sheaf that is ample in the sense of
`AlgebraicGeometry.Scheme.Modules.IsAmple`, then every finite subset of a fibre of a morphism
`f : X ⟶ S` lies in an affine open of `X`. -/
@[stacks 0B9B
  "case (5), an ample invertible sheaf on the source, at `Scheme.Modules.IsAmple`"]
theorem hasAffineFinitePointsInFibres_of_modulesIsAmple (f : X ⟶ S) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L]
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple X L) :
    HasAffineFinitePointsInFibres f :=
  hasAffineFinitePointsInFibres_of_isAmple f L
    (DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple X L hL)

end DCAG.HilbertFibreAffineOpen

end
