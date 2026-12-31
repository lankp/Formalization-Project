/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/InvertibleTwistDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.TensorExactness
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.TwistDegreeOne
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic

/-!
# Twists of a complex by an invertible module

Let `X` be a scheme and `L` an invertible `𝒪_X`-module.  Then `L` is flat, `L[0]` is a K-flat
complex, and the total complex of `K ⊗ L[0]` is the complex `p ↦ K^p ⊗ L`.

## Main definitions

* `DCAG.AmpleNonvanishing.termwiseTwist`: the complex `p ↦ K^p ⊗ L`.
* `DCAG.AmpleNonvanishing.totalTensorSingleTermwiseIso`: the total complex of `K ⊗ L[0]`.

## Main results

* `DCAG.AmpleNonvanishing.isFlat_of_isInvertibleModule`: invertible modules are flat.
* `DCAG.AmpleNonvanishing.kFlat_single_of_isInvertibleModule`: `L[0]` is K-flat.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CU, 05NE, 06YQ, 06YU
-/

@[expose] public noncomputable section

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample

universe u

namespace DCAG.AmpleNonvanishing

/-! ### The tensor product as a bifunctor -/

/-- The tensor product of modules on a scheme is additive in the first variable. -/
instance sheafTensor_additive (X : Scheme.{u}) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      X.toRingedSpace.sheaf).Additive :=
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.sheafTensor_additive X.toRingedSpace

/-- The tensor product of modules on a scheme is additive in the second variable. -/
instance sheafTensor_obj_additive (X : Scheme.{u})
    (N : _root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.toRingedSpace.sheaf)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      X.toRingedSpace.sheaf).obj N).Additive :=
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.sheafTensor_obj_additive
    X.toRingedSpace N

/-- The total complex of `K ⊗ N` exists, for complexes `K` and `N` of modules on a scheme. -/
instance hasMapBifunctor_sheafTensor (X : Scheme.{u})
    (K N : CochainComplex (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.toRingedSpace.sheaf)) ℤ) :
    HomologicalComplex.HasMapBifunctor K N
      (DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf) (ComplexShape.up ℤ) :=
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.hasMapBifunctor_sheafTensor
    X.toRingedSpace K N

/-! ### Invertible modules are flat -/

/-- An invertible module on a scheme is flat. -/
theorem isFlat_of_isInvertibleModule (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) L :=
  DCAG.SheafOfModules.isFlat_of_isInvertible (X := X.toRingedSpace) L inferInstance

/-- The powers `L^{⊗ n}`, for integers `n`, of an invertible module are flat. -/
theorem isFlat_tensorPowModule (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]
    (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf)
      (tensorPowModule X L n) :=
  isFlat_of_isInvertibleModule X (tensorPowModule X L n)

/-- An invertible module in degree zero is a K-flat complex. -/
theorem kFlat_single_of_isInvertibleModule (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] :
    DCAG.Duality.KFlatComplex
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L) :=
  DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat _ _
    (isFlat_of_isInvertibleModule X L) 0

/-! ### The termwise twist -/

/-- The complex `p ↦ K^p ⊗ L` with the differentials `d ⊗ 1`, for a complex `K` and a module `L`. -/
def termwiseTwist (X : Scheme.{u}) (L : X.Modules) (K : DCAG.Duality.TensorComplex X) :
    DCAG.Duality.TensorComplex X :=
  CochainComplex.KFlatBifunctor.rowComplex
    (DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf) K L

/-- The total complex of `K ⊗ L[0]` is the complex `p ↦ K^p ⊗ L`. -/
def totalTensorSingleTermwiseIso (X : Scheme.{u}) (L : X.Modules)
    (K : DCAG.Duality.TensorComplex X) :
    DCAG.Duality.totalTensorComplex K
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L) ≅ termwiseTwist X L K :=
  CochainComplex.KFlatBifunctor.totalSingleIso
    (DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf) K L

end DCAG.AmpleNonvanishing
