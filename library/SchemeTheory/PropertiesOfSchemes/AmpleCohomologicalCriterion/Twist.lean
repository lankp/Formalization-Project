/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCohomologicalCriterion/Twist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower

/-!
# The tensor product with an invertible module is exact

## Main results

* `DCAG.AmpleCohomologicalCriterion.isEquivalence_tensorRight`: `- ⊗ N` is an equivalence for an
  invertible module `N` on a scheme.
* `DCAG.AmpleCohomologicalCriterion.shortExact_map_tensorRight`: it preserves short exact sequences.

## Implementation notes

The category of modules is written with `DCAG.SheafOfModules.Tensor.ringSheaf`, on which
`DCAG.SheafOfModules.Tensor.sheafTensor` is defined.

## References

* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafInternalHom (isSheaf_structureRingPresheaf)

universe u

namespace DCAG.AmpleCohomologicalCriterion

/-- The functor `- ⊗ N` on modules on a scheme is additive. -/
instance additive_tensorRight (X : Scheme.{u}) (N : X.Modules) :
    Functor.Additive
      (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩))
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩).flip.obj N) :=
  DCAG.ProjTwistFunctor.additive_tensorRightFunctor _ _ N

/-- The functor `- ⊗ N` on modules on a scheme preserves zero morphisms. -/
instance preservesZeroMorphisms_tensorRight (X : Scheme.{u}) (N : X.Modules) :
    Functor.PreservesZeroMorphisms
      (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩))
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩).flip.obj N) :=
  inferInstance

/-- The functor `- ⊗ N` on modules on a scheme is an equivalence if `N` is invertible. -/
instance isEquivalence_tensorRight (X : Scheme.{u}) (N : X.Modules)
    [DCAG.Ample.IsInvertibleModule X N] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        (isSheaf_structureRingPresheaf X)⟩).flip.obj N).IsEquivalence :=
  DCAG.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X N

/-- The functor `- ⊗ N` preserves short exact sequences of modules on a scheme if `N` is
invertible. -/
theorem shortExact_map_tensorRight (X : Scheme.{u}) (N : X.Modules)
    [DCAG.Ample.IsInvertibleModule X N]
    {S : ShortComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩))} (hS : S.ShortExact) :
    (S.map ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        (isSheaf_structureRingPresheaf X)⟩).flip.obj N)).ShortExact :=
  DCAG.ProjTwistFunctor.shortExact_map_tensorRightFunctor X.presheaf
    (isSheaf_structureRingPresheaf X) N hS

end DCAG.AmpleCohomologicalCriterion
