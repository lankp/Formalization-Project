/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/Group.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.Skeletal
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.PicardGroup.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The Picard group as data, and its smallness

Let `O` be a sheaf of commutative rings on a site `(C, J)`. The isomorphism classes of invertible
sheaves of `O`-modules form an abelian group under the tensor product, the Picard group
`DCAG.SheafOfModules.PicardGroup`. It is small if the class of invertible sheaves of modules is
essentially small.

## Main definitions

* `DCAG.Picard.PicardGroupData`: an abelian group in bijection with the isomorphism classes whose
  addition is the tensor product.
* `DCAG.Picard.picardGroupData`: the Picard group as such data.

## Main results

* `DCAG.Picard.small_picardGroup_of_essentiallySmall`: the smallness of the Picard group.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 040B](https://stacks.math.columbia.edu/tag/040B)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open DCAG.SheafOfModules (IsInvertible InvertibleModules PicardGroup picardClassEquiv
  picardClass_tensorSheaf)

universe v u w

namespace DCAG.Picard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- An abelian group in bijection with the isomorphism classes of invertible sheaves of modules
whose addition is the tensor product. -/
structure PicardGroupData where
  /-- A type of isomorphism classes. -/
  carrier : Type (max u v (w + 1))
  /-- Identification of the carrier with the categorical isomorphism classes. -/
  classEquiv : Skeleton (InvertibleModules O hO) ≃ carrier
  /-- The abelian group structure on the carrier. -/
  addCommGroup : AddCommGroup carrier
  /-- Under `classEquiv`, tensor product represents addition. -/
  classEquiv_tensor :
    letI := addCommGroup
    ∀ (L N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      (hL : IsInvertible O hO L) (hN : IsInvertible O hO N)
      (hLN : IsInvertible O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
          (L)).obj (N)))),
      classEquiv (toSkeleton (C := InvertibleModules O hO) ⟨L, hL⟩) +
          classEquiv (toSkeleton (C := InvertibleModules O hO) ⟨N, hN⟩) =
        classEquiv (toSkeleton (C := InvertibleModules O hO)
          ⟨(((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
              (L)).obj (N)), hLN⟩)

/-- The Picard group, with its identification with the isomorphism classes of invertible sheaves of
modules. -/
noncomputable def picardGroupData : PicardGroupData O hO where
  carrier := PicardGroup O hO
  classEquiv := picardClassEquiv O hO
  addCommGroup := inferInstance
  classEquiv_tensor := picardClass_tensorSheaf O hO

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- If the class of invertible sheaves of modules is essentially small, then the Picard group is
small. -/
theorem small_picardGroup_of_essentiallySmall
    [LocallySmall.{max u v w} (SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))]
    [ObjectProperty.EssentiallySmall.{max u v w} (IsInvertible O hO)] :
    Small.{max u v w} (PicardGroup O hO) :=
  (small_congr (picardClassEquiv O hO)).1
    (small_skeleton_of_essentiallySmall (InvertibleModules O hO))

end DCAG.Picard
