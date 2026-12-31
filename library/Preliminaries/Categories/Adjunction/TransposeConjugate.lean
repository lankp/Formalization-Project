/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/TransposeConjugate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomMapLeftConjugate

/-!
# Transposes for two adjunctions with a morphism of left adjoints

Let `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` be adjunctions and let `α : L₂ ⟶ L₁` be a natural
transformation with conjugate `R₁ ⟶ R₂`. For `g : X ⟶ R₁ Y` the transpose of `g` followed by the
conjugate of `α` is `α` followed by the transpose of `g`.

## Main results

* `CategoryTheory.homEquiv_symm_conjugateEquiv`: the equation between the two transposes
-/

@[expose] public noncomputable section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

/-- Let `α : L₂ ⟶ L₁` and `g : X ⟶ R₁ Y`. The transpose under `L₂ ⊣ R₂` of `g` followed by the
conjugate of `α` is `α` followed by the transpose of `g` under `L₁ ⊣ R₁`. -/
public theorem homEquiv_symm_conjugateEquiv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    {X : C} {Y : D} (g : X ⟶ R₁.obj Y) :
    (adj₂.homEquiv X Y).symm (g ≫ (conjugateEquiv adj₁ adj₂ α).app Y) =
      α.app X ≫ (adj₁.homEquiv X Y).symm g := by
  have h := homEquiv_comp_conjugateEquiv adj₁ adj₂ α X Y ((adj₁.homEquiv X Y).symm g)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Equiv.symm_apply_apply]

end CategoryTheory

end
