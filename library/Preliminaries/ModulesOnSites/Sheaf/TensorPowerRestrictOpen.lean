/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerRestrictOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafOverSlice
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tensor products of modules commute with restriction to an open

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage

universe u

namespace DCAG.SheafOfModules.TensorPower

/-- The presheaf of rings of a ringed space is a sheaf. -/
theorem ringedSpaceIsSheaf (X : RingedSpace.{u, u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (X : TopCat))
      (ringPresheaf X.presheaf) :=
  (_root_.structureSheaf X.sheaf).property

/-- The functor from the opens of `U` to those of `X` is continuous. -/
@[sga "4 III 1.9.2"]
instance openImageFunctor_isContinuous {Z : TopCat.{u}} (U : Opens Z) :
    (U.isOpenEmbedding.functor).IsContinuous
      (Opens.grothendieckTopology ((Opens.toTopCat Z).obj U))
      (Opens.grothendieckTopology Z) :=
  U.isOpenEmbedding.functor_isContinuous

/-- The functor from the opens of `U` to those of `X` is cocontinuous. -/
instance openImageFunctor_isCocontinuous {Z : TopCat.{u}} (U : Opens Z) :
    (U.isOpenEmbedding.functor).IsCocontinuous
      (Opens.grothendieckTopology ((Opens.toTopCat Z).obj U))
      (Opens.grothendieckTopology Z) :=
  (IsOpenMap.adjunction U.isOpenEmbedding.isOpenMap).isCocontinuous_iff_coverPreserving _ _
    |>.mpr (coverPreserving_opens_map _)

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- The isomorphism `(M ⊗ L)|_U ≅ M|_U ⊗ L|_U`. -/
noncomputable def restrictTensorSheafIso
    (M L : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    (moduleRestriction X U).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj M).obj L) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨(restrictToOpen X U).presheaf, (restrictToOpen X U).IsSheaf⟩).obj
          ((moduleRestriction X U).obj M)).obj ((moduleRestriction X U).obj L) :=
  whiskerTensorSheafIso X.presheaf (ringedSpaceIsSheaf X) U.isOpenEmbedding.functor M L

end DCAG.SheafOfModules.TensorPower
