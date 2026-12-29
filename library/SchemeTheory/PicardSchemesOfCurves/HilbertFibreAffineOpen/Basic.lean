/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HilbertFibreAffineOpen/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeGroupSchemeQuotient
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne
public import SchemeTheory.PropertiesOfSchemes.AmpleAffineAvoidance.AmpleFiniteSet
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion

/-!
# Affine opens containing finite subsets of fibres, in seven cases

For a morphism `f : X ⟶ S`, the condition `AlgebraicGeometry.HasAffineFinitePointsInFibres f`
asks that every finite subset of a fibre of `f` lie in an affine open of `X`. It is the hypothesis
under which [Stacks, Tag 0B9A] represents the degree-`d` Hilbert functor of `X` over `S`. This
file proves that it holds in each of the seven cases of [Stacks, Tag 0B9B]: the source is
quasi-affine; the morphism is quasi-affine, quasi-projective or locally projective; or the source
carries an ample, an `f`-ample, or an `f`-very ample invertible sheaf.

## Main results

* `AlgebraicGeometry.hasAffineFinitePointsInFibres_of_isQuasiAffineHom`: case (2).
* `AlgebraicGeometry.hasAffineFinitePointsInFibres_of_isQuasiProjective`: case (3).
* `DCAG.HilbertFibreAffineOpen.hasAffineFinitePointsInFibres_of_isAmple` and
  `DCAG.HilbertFibreAffineOpen.hasAffineFinitePointsInFibres_of_modulesIsAmple`: case (5).

## References

* [Stacks Project, Tag 0B9B](https://stacks.math.columbia.edu/tag/0B9B)
* [Stacks Project, Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 01SK](https://stacks.math.columbia.edu/tag/01SK)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-! ### Cases (2) and (3) -/

namespace DCAG.HilbertFibreAffineOpen

variable {X S : Scheme.{u}}

/-! ### Case (5): an ample invertible sheaf on the source -/

/-- If `X` carries an ample invertible sheaf then every finite subset of a fibre of any
`f : X ⟶ S` lies in an affine open of `X`. -/
@[stacks 0B9B "case (5), an ample invertible sheaf on the source"]
theorem hasAffineFinitePointsInFibres_of_isAmple (f : X ⟶ S) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (hL : DCAG.Ample.IsAmple X L) :
    HasAffineFinitePointsInFibres f := fun _ _ hE _ =>
  DCAG.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample L hL hE

/-- If `X` carries an invertible sheaf that is ample in the sense of
`AlgebraicGeometry.Scheme.Modules.IsAmple`, then every finite subset of a fibre of any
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
