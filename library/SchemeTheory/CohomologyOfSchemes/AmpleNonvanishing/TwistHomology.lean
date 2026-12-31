/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/TwistHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.InvertibleTwistDerived

/-!
# Cohomology sheaves of a twist

Let `X` be a scheme and `L` an invertible `𝒪_X`-module.  Then `- ⊗ L` is exact, and
`H^p(K ⊗ L) ≅ H^p(K) ⊗ L` for every complex `K` of `𝒪_X`-modules.

## Main definitions

* `DCAG.AmpleNonvanishing.termwiseTwistHomologyIso`: this isomorphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BQR
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample

universe u

namespace DCAG.AmpleNonvanishing

/-- The functor `- ⊗ L` is additive. -/
instance sheafTensorFlipObj_additive (X : Scheme.{u}) (L : X.Modules) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).flip.obj
      L).Additive where
  map_add {_ _ f g} := congrArg (fun φ ↦ φ.app L)
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).map_add
      (f := f) (g := g))

/-- The functor `- ⊗ L` is exact for an invertible module `L`. -/
theorem exactFunctor_sheafTensorFlipObj_of_isInvertibleModule (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] :
    exactFunctor _ _
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).flip.obj L) :=
  DCAG.SheafOfModules.exactFunctor_sheafTensorFlip_of_isFlat _ L
    (isFlat_of_isInvertibleModule X L)

/-- The isomorphism `H^p(K ⊗ L) ≅ H^p(K) ⊗ L`, for a complex `K` and an invertible module `L`. -/
def termwiseTwistHomologyIso (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]
    (K : DCAG.Duality.TensorComplex X) (p : ℤ) :
    (termwiseTwist X L K).homology p ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).obj
        (K.homology p)).obj L :=
  letI hex := exactFunctor_sheafTensorFlipObj_of_isInvertibleModule X L
  letI : PreservesFiniteLimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).flip.obj
        L) := hex.1
  letI : PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).flip.obj
        L) := hex.2
  (DCAG.DerivedCategoryHomology.mapHomologicalComplexHomologyIso
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).flip.obj L)
    (ComplexShape.up ℤ) p).app K

end DCAG.AmpleNonvanishing
