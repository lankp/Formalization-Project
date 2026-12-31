/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/SymmetricToLaurentEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraEpiDegree
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.Laurent

/-!
# Multiplication in the Laurent algebra is locally surjective

Let `L` be an invertible module on a scheme. A local section of `L^{⊗ (i + j)}` is locally a sum of
products of sections of `L^{⊗ i}` and `L^{⊗ j}`.

## Main definitions

* `DCAG.LineBundle.Situation.laurentMulPresheaf`: multiplication of the Laurent algebra of the line
  bundle in the degrees `i` and `j`, as a morphism of presheaves of modules out of the objectwise
  tensor product: the unit of the sheafification defining the tensor product sheaf, followed by the
  coherent multiplication isomorphism `L^{⊗ i} ⊗ L^{⊗ j} ≅ L^{⊗ (i + j)}` ([Stacks, Tag 01CU]).

## Main results

* `DCAG.LineBundle.Situation.isLocallySurjective_laurentMulPresheaf`: multiplication of the Laurent
  algebra of the line bundle is locally surjective in every pair of degrees: a local section of
  `L^{⊗ (i + j)}` is locally a sum of products of homogeneous sections of degrees `i` and `j`.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry

open scoped TensorProduct

universe u

namespace DCAG.LineBundle

open DCAG.SheafOfModules DCAG.SheafOfModules.TensorPower

section SealedUnit

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The unit of the sealed sheafification of the tensor product, with the plain forgetful functor as
right adjoint, is locally surjective. -/
private theorem isLocallySurjective_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{u} (Tensor.ringSheaf R).obj) :
    PresheafOfModules.IsLocallySurjective J
      ((Tensor.sheafificationForgetAdjunction R).unit.app M) := by
  rw [Tensor.sheafificationForgetAdjunction_unit_app]
  exact isLocallySurjective_comp inferInstance (isLocallySurjective_of_isIso _ inferInstance)

end SealedUnit

variable (D : Situation.{u})

/-- Multiplication of the Laurent algebra of the line bundle in the degrees `i` and `j`, as a
morphism of presheaves of modules out of the objectwise tensor product: the unit of the
sheafification defining the tensor product sheaf, followed by the coherent multiplication
isomorphism `L^{⊗ i} ⊗ L^{⊗ j} ≅ L^{⊗ (i + j)}` ([Stacks, Tag 01CU]). -/
noncomputable def Situation.laurentMulPresheaf (i j : ℤ) :
    PresheafOfModules.tensorObj (D.laurentAlgebra.piece i).val
        (D.laurentAlgebra.piece j).val ⟶ (D.laurentAlgebra.piece (i + j)).val :=
  (Invertible.structureSheafificationAdjunction D.X.sheaf.obj D.X.ringCatSheaf.property).unit.app
      (PresheafOfModules.tensorObj (D.laurentAlgebra.piece i).val (D.laurentAlgebra.piece j).val) ≫
    (coherentMulIso D.X.sheaf.obj D.X.ringCatSheaf.property D.L i j).hom.val

/-- Multiplication of the Laurent algebra of the line bundle is locally surjective in every pair of
degrees: a local section of `L^{⊗ (i + j)}` is locally a sum of products of homogeneous sections of
degrees `i` and `j`. -/
theorem Situation.isLocallySurjective_laurentMulPresheaf (i j : ℤ) :
    PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥D.X)
      (D.laurentMulPresheaf i j) := by
  have hiso : IsIso (coherentMulIso D.X.sheaf.obj D.X.ringCatSheaf.property D.L i j).hom.val :=
    ((SheafOfModules.forget
      (TensorSheafification.structureSheaf D.X.sheaf.obj D.X.ringCatSheaf.property)).mapIso
        (coherentMulIso D.X.sheaf.obj D.X.ringCatSheaf.property D.L i j)).isIso_hom
  exact isLocallySurjective_comp (isLocallySurjective_sheafificationForgetAdjunction_unit_app _ _)
    (isLocallySurjective_of_isIso _ hiso)

end DCAG.LineBundle
