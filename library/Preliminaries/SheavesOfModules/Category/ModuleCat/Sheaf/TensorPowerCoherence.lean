/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import Preliminaries.Tags.StacksAttribute

/-!
# Invertibility of the tensor powers of an invertible sheaf of modules

## Main definitions

* `DCAG.SheafOfModules.tensorSheafBraiding`: the braiding of the tensor product sheaf: the
  sheafification of the braiding of the underlying presheaves of modules.

## Main results

* `DCAG.SheafOfModules.tensorSheafBraiding_trans_self`: the braiding of the tensor product sheaf is
  a symmetry: braiding twice is the identity.
* `DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower`: every integer tensor power of an
  invertible sheaf of modules is invertible.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The braiding of the tensor product sheaf: the sheafification of the braiding of the underlying
presheaves of modules. -/
noncomputable def tensorSheafBraiding
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj N ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj M :=
  (DCAG.SheafOfModules.Tensor.sheafification
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso
      (braidingVal O hO N M)

/-- The underlying morphism of the braiding of the tensor product sheaf. -/
private theorem tensorSheafBraiding_hom
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (tensorSheafBraiding O hO M N).hom =
      (DCAG.SheafOfModules.Tensor.sheafification
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map
          (braidingVal O hO N M).hom :=
  rfl

/-- The braiding of the tensor product sheaf is a symmetry: braiding twice is the identity. -/
theorem tensorSheafBraiding_trans_self
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    tensorSheafBraiding O hO M N ≪≫ tensorSheafBraiding O hO N M = Iso.refl _ := by
  refine Iso.ext ?_
  rw [Iso.trans_hom, tensorSheafBraiding_hom, tensorSheafBraiding_hom]
  exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (SymmetricCategory.symmetry M.val N.val)).trans
      (CategoryTheory.Functor.map_id _ _))

namespace TensorPower

variable (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

/-- Every integer tensor power of an invertible sheaf of modules is invertible. -/
@[stacks 01CU "tensor powers are invertible", instance]
theorem isInvertible_tensorPower [IsInvertible O hO L] (n : ℤ) :
    IsInvertible O hO (tensorPower O hO L n) := by
  induction n using Int.induction_on with
  | zero => exact isInvertible_unit O hO
  | succ i ih =>
      have := ih
      have : IsInvertible O hO (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          (tensorPower O hO L i)).obj L) :=
        tensorProduct_isInvertible O hO _ L
      exact isInvertible_of_iso O hO (tensorPowerSuccIso O hO L i)
  | pred i ih =>
      have := ih
      refine isInvertible_of_tensor_isInvertible O hO _ L
        (isInvertible_of_iso O hO
          (tensorPowerSuccIso O hO L (-(i : ℤ) - 1) ≪≫
            tensorPowerReindex O hO L (by ring : -(i : ℤ) - 1 + 1 = -(i : ℤ))).symm)

end TensorPower

end DCAG.SheafOfModules

end
