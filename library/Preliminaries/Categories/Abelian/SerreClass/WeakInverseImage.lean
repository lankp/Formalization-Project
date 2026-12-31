/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/SerreClass/WeakInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak

/-!
# Inverse images of weak Serre classes

Let `F : C ⥤ D` be an exact functor between abelian categories and let `P` be a weak Serre class of
objects of `D`. The objects `X` such that `F X` lies in `P` form a weak Serre class.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderKernels_inverseImage`,
  `CategoryTheory.ObjectProperty.isClosedUnderCokernels_inverseImage`: inverse images are closed
  under kernels and cokernels
* `CategoryTheory.ObjectProperty.isWeakSerreClass_inverseImage`: the inverse image is a weak Serre
  class

## References

* [Stacks Project, Tag 0754](https://stacks.math.columbia.edu/tag/0754)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The inverse image under a left exact functor of a class that is closed under kernels is closed
under kernels. -/
instance isClosedUnderKernels_inverseImage (P : ObjectProperty D) [P.IsClosedUnderKernels]
    [P.IsClosedUnderIsomorphisms] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] : (P.inverseImage F).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    refine P.prop_of_iso ((F.mapIso
      (IsLimit.conePointUniqueUpToIso hk (kernelIsKernel f))).trans
        (PreservesKernel.iso F f)).symm ?_
    exact P.prop_kernel (F.map f) hf.1 hf.2

/-- The inverse image under a right exact functor of a class that is closed under cokernels is
closed under cokernels. -/
instance isClosedUnderCokernels_inverseImage (P : ObjectProperty D) [P.IsClosedUnderCokernels]
    [P.IsClosedUnderIsomorphisms] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteColimits F] : (P.inverseImage F).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    refine P.prop_of_iso ((F.mapIso
      (IsColimit.coconePointUniqueUpToIso hk (cokernelIsCokernel f))).trans
        (PreservesCokernel.iso F f)).symm ?_
    exact P.prop_cokernel (F.map f) hf.1 hf.2

/-- The inverse image of a weak Serre class under an exact functor is a weak Serre class. -/
instance isWeakSerreClass_inverseImage (P : ObjectProperty D) [P.IsWeakSerreClass]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] : (P.inverseImage F).IsWeakSerreClass where

/-- Let `F` be an exact functor and let `Q` be a weak Serre class. If `P A` holds if and only if
`Q (F A)` does, then `P` is a weak Serre class. -/
theorem isWeakSerreClass_of_iff {P : ObjectProperty C} (Q : ObjectProperty D)
    [Q.IsWeakSerreClass] (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (h : ∀ A : C, P A ↔ Q (F.obj A)) : P.IsWeakSerreClass := by
  have hPQ : P = Q.inverseImage F := funext fun A ↦ propext (h A)
  subst hPQ
  infer_instance

end CategoryTheory.ObjectProperty

end
