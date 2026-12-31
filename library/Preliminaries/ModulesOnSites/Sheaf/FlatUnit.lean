/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatUnit.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/FlatRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the structure sheaf in general
universes; docstrings.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatTransport
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.ModulesOnSites.TensorUnit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatCoverTensorExactness

/-!
# The structure sheaf is flat

Let `(C, O)` be a ringed site. The structure sheaf `O` is a flat module, because `- ⊗ O` is
isomorphic to the identity. The zero module is flat.

## Main results

* `DCAG.SheafOfModules.isFlat_unit`
* `DCAG.SheafOfModules.isFlat_of_isZero`

## References

* [Stacks Project, Tag 05NI](https://stacks.math.columbia.edu/tag/05NI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})

/-- The structure sheaf is flat. -/
theorem isFlat_unit : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O)
    (_root_.SheafOfModules.unit (ringSheaf O)) :=
  isFlat_of_exactFunctor_sheafTensorFlip O _ ((exactFunctor _ _).prop_of_iso
    (sheafTensorUnitNatIsoFreeSections O).symm
      ((exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩))

/-- The zero module is flat. -/
theorem isFlat_of_isZero {M : _root_.SheafOfModules.{w} (ringSheaf O)} (hM : IsZero M) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) M := by
  let O' := _root_.SheafOfModules.unit (ringSheaf O)
  exact FlatRetract.isFlat_of_iso O ((isZero_kernel_of_mono (𝟙 O')).iso hM)
    (FlatTwoOutOfThree.isFlat_left_of_shortExact O (.mk _ (𝟙 O') (kernel.condition _))
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) } (isFlat_unit O)
      (isFlat_unit O))

end DCAG.SheafOfModules
