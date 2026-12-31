/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormulaMap/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison

/-!
# The projection formula map on a ringed space

For a morphism $f : X \to Y$ of ringed spaces, an $\mathcal{O}_X$-module $G$ and an
$\mathcal{O}_Y$-module $H$ there is a natural map
$$f_*G \otimes H \to f_*(G \otimes f^*H).$$

## Main definitions

* `DCAG.ProjectionFormula.projectionFormulaMap'`: the map.  For schemes it is
  `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap`.

## Main results

* `DCAG.ProjectionFormula.projectionFormulaMap'_natural`: the map is natural in both modules.

## References

* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction DCAG.RingedSpace
open scoped CategoryTheory.Prod

namespace DCAG.ProjectionFormula

universe u

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The map $f_*G \otimes H \to f_*(G \otimes f^*H)$ for a morphism $f : X \to Y$ of ringed spaces,
an $\mathcal{O}_X$-module $G$ and an $\mathcal{O}_Y$-module $H$.  It is adjoint to $f^*(f_*G \otimes
H) \to f^*f_*G \otimes f^*H \to G \otimes f^*H$. -/
noncomputable def projectionFormulaMap'
    (G : SheafOfModules.{u} (structureRingSheaf X))
    (H : SheafOfModules.{u} (structureRingSheaf Y)) :
    ((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩))).obj
        ((pushforwardFunctor f).obj G, H) ⟶
      (pushforwardFunctor f).obj
        (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩))).obj
          (G, (pullbackFunctor f).obj H)) :=
  adjunctionTensorMap (pullbackAdjunction f)
    ((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩)))
    ((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)))
    (comparisonNatTrans f) G H

/-- The projection formula map is natural in both modules. -/
@[reassoc]
lemma projectionFormulaMap'_natural
    {G G' : SheafOfModules.{u} (structureRingSheaf X)}
    {H H' : SheafOfModules.{u} (structureRingSheaf Y)} (g : G ⟶ G') (k : H ⟶ H') :
    ((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩))).map
        ((pushforwardFunctor f).map g ×ₘ k) ≫ projectionFormulaMap' f G' H' =
      projectionFormulaMap' f G H ≫ (pushforwardFunctor f).map
        (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩))).map
          (g ×ₘ (pullbackFunctor f).map k)) :=
  adjunctionTensorMap_natural (pullbackAdjunction f)
    ((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩)))
    ((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)))
    (comparisonNatTrans f) g k

end DCAG.ProjectionFormula

end
