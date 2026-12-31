/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentFiniteProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure

/-!
# Finite products of quasi-coherent modules

## Main results

* `SheafOfModules.isQuasicoherentOnSite_isClosedUnderBinaryCoproducts`: the coproduct of two
  quasi-coherent modules is quasi-coherent.
* `SheafOfModules.isQuasicoherentOnSite_isClosedUnderFiniteProducts`: finite products of
  quasi-coherent modules are quasi-coherent.
* `SheafOfModules.isQuasicoherentOnSite_biprod`: the direct sum of two quasi-coherent modules is
  quasi-coherent.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The coproduct of two quasi-coherent modules is quasi-coherent. -/
instance isQuasicoherentOnSite_isClosedUnderBinaryCoproducts (R : Sheaf J RingCat.{r}) :
    (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderBinaryCoproducts :=
  isClosedUnderBinaryCoproducts_isQuasicoherentOnSite R
    fun M _ _ f h ↦ DCAG.SheafOfModules.hasGlobalPresentation_overMap M f h

/-- Finite products of quasi-coherent modules are quasi-coherent. -/
instance isQuasicoherentOnSite_isClosedUnderFiniteProducts (R : Sheaf J RingCat.{r}) :
    (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_isQuasicoherentOnSite R
    fun M _ _ f h ↦ DCAG.SheafOfModules.hasGlobalPresentation_overMap M f h

variable {R : Sheaf J RingCat.{r}}

/-- The direct sum of two quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherentOnSite_biprod {M N : SheafOfModules.{m} R} [HasBinaryBiproduct M N]
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (M ⊞ N).IsQuasicoherentOnSite :=
  IsQuasicoherentOnSite.biprod
    (fun M _ _ f h ↦ DCAG.SheafOfModules.hasGlobalPresentation_overMap M f h) hM hN

end SheafOfModules

end
