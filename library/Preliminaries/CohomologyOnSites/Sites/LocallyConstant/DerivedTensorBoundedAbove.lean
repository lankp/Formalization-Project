/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/LocallyConstant/DerivedTensorBoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Tags.StacksAttribute

/-!
# Weak Serre classes are closed under finite coproducts

## Main results

* `DCAG.ConstantSheaf.isClosedUnderFiniteCoproducts_of_isWeakSerreClass`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.ConstantSheaf

universe w v u

/-! ### Terms of a total complex -/

section TotalComplex

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Preadditive A] [Preadditive B] [Preadditive D]

/-- A weak Serre class is closed under finite coproducts: it contains zero, is closed under
isomorphism, and contains the biproduct of any two of its objects. -/
theorem isClosedUnderFiniteCoproducts_of_isWeakSerreClass {E : Type*} [Category* E] [Abelian E]
    (W : ObjectProperty E) [W.IsWeakSerreClass] : W.IsClosedUnderFiniteCoproducts := by
  have : W.IsClosedUnderBinaryCoproducts :=
    ObjectProperty.IsClosedUnderColimitsOfShape.mk' (fun _ ⟨F, hF⟩ => W.prop_of_iso
      ((biprod.isoCoprod _ _).trans (HasColimit.isoOfNatIso (diagramIsoPair F)).symm)
      (W.prop_biprod (hF ⟨.left⟩) (hF ⟨.right⟩)))
  exact ObjectProperty.IsClosedUnderFiniteCoproducts.mk'

end TotalComplex

end DCAG.ConstantSheaf

end
