/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RestrictModulesMonoidalSheafTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RestrictModulesMonoidal
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Restriction of modules to an open is monoidal for the tensor product sheaf

The category of modules on a ringed space has three monoidal structures: the localization of the
tensor product of presheaves, the strict one of `DCAG.SheafOfModules.Strict.monoidalCategory`, and
`SheafOfModules.monoidalCategorySheafTensor`, on which the derived tensor product rests. The
identity functor is monoidal between any two of them. So the restriction to an open, which is
monoidal for the first, is monoidal for the other two.

## Main definitions

* `DCAG.Cohomology.LeftDualPerfect.restrictModulesRingStrictMonoidal`: the restriction to an open is
  monoidal for the strict structure.
* `DCAG.Cohomology.LeftDualPerfect.restrictModulesRingMonoidalSheafTensor`: the restriction to an
  open is monoidal for `SheafOfModules.monoidalCategorySheafTensor`.

## Implementation notes

The monoidal structures are explicit arguments, since instance search cannot tell two structures on
one category apart.

## References

* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 00XB](https://stacks.math.columbia.edu/tag/00XB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace
open DCAG.RingedSpace

universe u

namespace DCAG.Cohomology.LeftDualPerfect

variable (X : RingedSpace.{u, u}) (U : Opens X)

/-- The strict monoidal structure on the modules on a ringed space. -/
local macro "strictOn " Y:term:max : term =>
  `(DCAG.SheafOfModules.Strict.monoidalCategory ($Y).sheaf.obj
    (DCAG.SheafOfModules.Tensor.ringSheaf ($Y).sheaf).property)

/-- The restriction to an open between the copies of the categories of modules that carry the
localized monoidal structure. It is reducible since it only abbreviates `restrictModulesRing`. -/
abbrev restrictModulesRingLocalized :
    DCAG.SheafOfModules.SliceRestriction.localizedSrc X.presheaf
        (structureSheafRing X).property ⥤
      DCAG.SheafOfModules.SliceRestriction.localizedSrc
        (X.restrict U.isOpenEmbedding).presheaf
        (structureSheafRing (X.restrict U.isOpenEmbedding)).property :=
  DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U

/-- The restriction to an open is monoidal for the localized structures. -/
@[instance_reducible]
def restrictModulesRingLocalizedMonoidal :
    (restrictModulesRingLocalized X U).Monoidal :=
  restrictModulesRingMonoidal X U

/-- The restriction of sheaves of modules on a ringed space to an open is monoidal for the strict
structures, whose tensor product is the tensor product sheaf. -/
@[instance_reducible]
def restrictModulesRingStrictMonoidal :
    @Functor.Monoidal _ _
      (strictOn X) _ _
      (strictOn (X.restrict U.isOpenEmbedding))
      (DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U) :=
  letI : MonoidalCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
        (structureSheafRing X).property)) :=
    (strictOn X)
  letI : MonoidalCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf
        (X.restrict U.isOpenEmbedding).presheaf
        (structureSheafRing (X.restrict U.isOpenEmbedding)).property)) :=
    (strictOn (X.restrict U.isOpenEmbedding))
  @Functor.Monoidal.instComp _ _
      (strictOn X) _ _ _ _ _
      (strictOn (X.restrict U.isOpenEmbedding))
      (DCAG.SheafOfModules.Strict.toLocalizedMonoidal X.presheaf
        (structureSheafRing X).property) _
      (DCAG.SheafOfModules.SliceRestriction.toLocalizedMonoidalMonoidal X.presheaf
        (structureSheafRing X).property)
    (@Functor.Monoidal.instComp _ _ _ _ _ _ _ _
      (strictOn (X.restrict U.isOpenEmbedding))
      (restrictModulesRingLocalized X U)
      (DCAG.SheafOfModules.SliceRestriction.fromLocalizedMonoidal
        (X.restrict U.isOpenEmbedding).presheaf
        (structureSheafRing (X.restrict U.isOpenEmbedding)).property)
      (restrictModulesRingLocalizedMonoidal X U)
      (DCAG.SheafOfModules.SliceRestriction.fromLocalizedMonoidalMonoidal
        (X.restrict U.isOpenEmbedding).presheaf
        (structureSheafRing (X.restrict U.isOpenEmbedding)).property))

/-- The restriction of sheaves of modules on a ringed space to an open is monoidal for
`SheafOfModules.monoidalCategorySheafTensor` on both sides. -/
@[instance_reducible]
def restrictModulesRingMonoidalSheafTensor :
    @Functor.Monoidal _ _
      (_root_.SheafOfModules.monoidalCategorySheafTensor X.sheaf) _ _
      (_root_.SheafOfModules.monoidalCategorySheafTensor
        (X.restrict U.isOpenEmbedding).sheaf)
      (DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U) :=
  @Functor.Monoidal.instComp _ _ (_root_.SheafOfModules.monoidalCategorySheafTensor X.sheaf) _ _
      (strictOn X) _ _
      (_root_.SheafOfModules.monoidalCategorySheafTensor
        (X.restrict U.isOpenEmbedding).sheaf) (𝟭 _) _
      (_root_.SheafOfModules.idMonoidalSheafTensorToStrict X.sheaf)
    (@Functor.Monoidal.instComp _ _
      (strictOn X) _ _
      (strictOn (X.restrict U.isOpenEmbedding))
      _ _
      (_root_.SheafOfModules.monoidalCategorySheafTensor
        (X.restrict U.isOpenEmbedding).sheaf)
      (DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U) (𝟭 _)
      (restrictModulesRingStrictMonoidal X U)
      (_root_.SheafOfModules.idMonoidalStrictToSheafTensor
        (X.restrict U.isOpenEmbedding).sheaf))

end DCAG.Cohomology.LeftDualPerfect

end
