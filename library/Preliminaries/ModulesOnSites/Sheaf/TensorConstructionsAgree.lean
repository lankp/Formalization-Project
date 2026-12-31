/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorConstructionsAgree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace

/-!
# Tensor products of morphisms of sheaves of modules on a ringed space

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace DCAG.TensorSheafDedup

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- The morphism `f ⊗ g` of sheaves of modules is the sheafification of the tensor product of the
morphisms of presheaves. -/
theorem tensorSheafMap_eq_sheafifyMap
    {A A' B B' : SheafOfModules.{u} (structureSheafRing
      X)}
    (f : A ⟶ A') (g : B ⟶ B') :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((X)).presheaf, ((X)).IsSheaf⟩)).map ((f, g) : (_, _) ⟶ (_, _))) =
      (DCAG.SheafOfModules.Tensor.sheafification
        ⟨X.presheaf, X.IsSheaf⟩).map (f.val ⊗ₘ g.val) :=
  DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf f g

end DCAG.TensorSheafDedup
