/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCohomologicalCriterion/Twist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic

/-!
# Tensoring by an invertible module on a scheme is exact

For a scheme `X` and an invertible `𝒪_X`-module `N`, tensoring on the right by `N` is an
autoequivalence of the category of `𝒪_X`-modules, and hence carries short exact sequences to
short exact sequences. In particular, for subobjects `I' ≤ I` of an `𝒪_X`-module, the sequence
`0 → I' ⊗ N → I ⊗ N → (I/I') ⊗ N → 0` is short exact, as used in the proof of [Stacks, Tag 0B5P].

## Main results

* `DCAG.AmpleCohomologicalCriterion.additive_tensorRight`, `preservesZeroMorphisms_tensorRight`
  and `isEquivalence_tensorRight`: tensoring on the right by an `𝒪_X`-module is additive and
  preserves zero morphisms, and it is an equivalence when the module is invertible.
* `DCAG.AmpleCohomologicalCriterion.shortExact_map_tensorRight`: **tensoring a short exact
  sequence of `𝒪_X`-modules by an invertible module is short exact.**

## Implementation notes

The category of `𝒪_X`-modules is written as
`SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, _⟩)`, with the sheaf
condition `DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X`; this is the category the
bifunctor `DCAG.SheafOfModules.Tensor.sheafTensor` acts on.

## References

* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafInternalHom (isSheaf_structureRingPresheaf)

universe u

namespace DCAG.AmpleCohomologicalCriterion

/-- Tensoring on the right by a fixed `𝒪_X`-module on a scheme is additive. -/
instance additive_tensorRight (X : Scheme.{u}) (N : X.Modules) :
    Functor.Additive
      (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩))
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩).flip.obj N) :=
  DCAG.ProjTwistFunctor.additive_tensorRightFunctor _ _ N

/-- Tensoring on the right by a fixed `𝒪_X`-module preserves zero morphisms. -/
instance preservesZeroMorphisms_tensorRight (X : Scheme.{u}) (N : X.Modules) :
    Functor.PreservesZeroMorphisms
      (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩))
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheaf_structureRingPresheaf X)⟩).flip.obj N) :=
  inferInstance

/-- **Tensoring on the right by an invertible `𝒪_X`-module is an autoequivalence of
`X.Modules`.** -/
instance isEquivalence_tensorRight (X : Scheme.{u}) (N : X.Modules)
    [DCAG.Ample.IsInvertibleModule X N] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        (isSheaf_structureRingPresheaf X)⟩).flip.obj N).IsEquivalence :=
  DCAG.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X N

/-- **Tensoring a short exact sequence of `𝒪_X`-modules by an invertible module is short
exact.** -/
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

end
