/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/TensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.Tags.StacksAttribute

/-!
# The map of tensor products of associated sheaves

Module maps `M ⟶ M'` and `N ⟶ N'` over `R` induce a map `M̃ ⊗ Ñ ⟶ M̃' ⊗ Ñ'` of sheaves on `Spec R`.
The tensor product of sheaves of modules is `DCAG.SheafOfModules.Tensor.sheafTensor`.

## Main definitions

* `AlgebraicGeometry.tildeTensorSheafMap`
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry

universe u

/-- The map `M̃ ⊗ Ñ ⟶ M̃' ⊗ Ñ'` between tensor-product sheaves on `Spec R` induced by module
maps `f : M ⟶ M'` and `g : N ⟶ N'`. -/
noncomputable def tildeTensorSheafMap (R : CommRingCat.{u})
    {M M' N N' : ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N') :
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(Spec R).presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ (Spec R).presheaf (forget₂ CommRingCat RingCat)
        (Spec R).ringCatSheaf.2⟩).obj (tilde M)).obj (tilde N) ⟶
      ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(Spec R).presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (Spec R).presheaf (forget₂ CommRingCat RingCat)
          (Spec R).ringCatSheaf.2⟩).obj (tilde M')).obj (tilde N') :=
  (DCAG.SheafOfModules.Tensor.sheafification ⟨(Spec R).presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ (Spec R).presheaf (forget₂ CommRingCat RingCat)
        (Spec R).ringCatSheaf.2⟩).map
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := (Spec R).presheaf)
      (tilde.map f).val (tilde.map g).val)

end AlgebraicGeometry
