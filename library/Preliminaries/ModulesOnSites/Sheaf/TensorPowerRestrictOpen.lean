/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerRestrictOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafOverSlice
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tensor powers commute with restriction to an open of a ringed space

Let `X` be a ringed space, `U ⊆ X` open, and `L` a sheaf of `𝒪_X`-modules invertible on `X` and
on `U`. Then

`(L^{⊗ n})|_U ≅ (L|_U)^{⊗ n}` for every `n : ℤ`,

where restriction is `DCAG.Cohomology.HigherDirectImage.moduleRestriction` and the tensor power
is `DCAG.SheafOfModules.TensorPower.tensorPower`, the image of the structure sheaf under the
`n`th power of the autoequivalence `- ⊗ L`.

## Main results

* `DCAG.SheafOfModules.TensorPower.ringedSpaceIsSheaf`: the structure sheaf of a ringed space,
  as a presheaf of rings, is a sheaf.
* `DCAG.SheafOfModules.TensorPower.openImageFunctor_isCocontinuous`: the open-image functor
  `Opens U ⥤ Opens X` is cocontinuous.
* `DCAG.SheafOfModules.TensorPower.restrictTensorSheafIso`: `(M ⊗ L)|_U ≅ M|_U ⊗ L|_U`.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage

universe u

namespace DCAG.SheafOfModules.TensorPower

/-- The structure presheaf of a ringed space, as a presheaf of not-necessarily-commutative rings,
is a sheaf. -/
theorem ringedSpaceIsSheaf (X : RingedSpace.{u, u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (X : TopCat))
      (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf X.presheaf) :=
  (_root_.structureSheaf X.sheaf).property

/-- The open-image functor `Opens U ⥤ Opens X` of an open subset is continuous. -/
@[sga "4 III 1.9.2"]
instance openImageFunctor_isContinuous {Z : TopCat.{u}} (U : Opens Z) :
    (U.isOpenEmbedding.functor).IsContinuous
      (Opens.grothendieckTopology ((Opens.toTopCat Z).obj U))
      (Opens.grothendieckTopology Z) :=
  U.isOpenEmbedding.functor_isContinuous

/-- The open-image functor `Opens U ⥤ Opens X` of an open subset is cocontinuous. -/
instance openImageFunctor_isCocontinuous {Z : TopCat.{u}} (U : Opens Z) :
    (U.isOpenEmbedding.functor).IsCocontinuous
      (Opens.grothendieckTopology ((Opens.toTopCat Z).obj U))
      (Opens.grothendieckTopology Z) :=
  (IsOpenMap.adjunction U.isOpenEmbedding.isOpenMap).isCocontinuous_iff_coverPreserving _ _
    |>.mpr (coverPreserving_opens_map _)

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- The isomorphism `(M ⊗ L)|_U ≅ M|_U ⊗ L|_U` of sheaves of modules on a ringed space. -/
noncomputable def restrictTensorSheafIso
    (M L : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    (moduleRestriction X U).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj M).obj L) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨(restrictToOpen X U).presheaf, (restrictToOpen X U).IsSheaf⟩).obj
          ((moduleRestriction X U).obj M)).obj ((moduleRestriction X U).obj L) :=
  whiskerTensorSheafIso X.presheaf (ringedSpaceIsSheaf X) U.isOpenEmbedding.functor M L

end DCAG.SheafOfModules.TensorPower
