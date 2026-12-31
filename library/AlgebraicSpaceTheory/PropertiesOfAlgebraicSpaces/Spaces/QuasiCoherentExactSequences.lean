/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCoherentExactSequences.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Kernels of morphisms of quasi-coherent modules in a smaller universe

## Main results

* `SheafOfModules.isClosedUnderKernels_isQuasicoherentOnSite_of_ulift`: kernels of morphisms of
  quasi-coherent modules are quasi-coherent if this holds for modules with sections in a larger
  universe.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- On a site, kernels of morphisms of quasi-coherent modules with sections in `Type m` are
quasi-coherent if this holds for modules with sections in a universe that contains the site, the
rings and `Type m`. -/
theorem isClosedUnderKernels_isQuasicoherentOnSite_of_ulift
    (h : (isQuasicoherentOnSite.{u, v, r, max u v r m} R).IsClosedUnderKernels) :
    (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderKernels where
  kernels_le := by
    have := h
    rintro _ ⟨f, k, hk, hM, hN⟩
    refine IsQuasicoherentOnSite.of_iso
      (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hk) ?_
    have lift : ∀ {X : SheafOfModules.{m} R}, X.IsQuasicoherentOnSite →
        IsQuasicoherentOnSite
          ((uliftForPresentationFunctor.{u, v, r, m, max u v r} (R := R)).obj X) :=
      fun hX ↦ isQuasicoherentOnSite_uliftForPresentation hX
    have hker := (isQuasicoherentOnSite.{u, v, r, max u v r m} R).prop_kernel
      ((uliftForPresentationFunctor.{u, v, r, m, max u v r} (R := R)).map f) (lift hM) (lift hN)
    exact IsQuasicoherentOnSite.of_uliftForPresentation
      (IsQuasicoherentOnSite.of_iso
        (PreservesKernel.iso (uliftForPresentationFunctor.{u, v, r, m, max u v r} (R := R)) f).symm
          hker)

end SheafOfModules
