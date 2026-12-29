/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorConstructionsAgree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf

/-!
# The ringed-space tensor product of sheaves of modules agrees with the monoidal one

For a ringed space `X`, the module
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace` describes the
tensor
product
of two presheaves of `𝒪_X`-modules as the presheaf `U ↦ ℱ(U) ⊗_{𝒪_X(U)} 𝒢(U)`, and the tensor
product of two sheaves of modules as its sheafification. This file shows that these are
definitionally the tensor products coming from Mathlib's monoidal structure on presheaves of
modules, on objects and on morphisms, before and after sheafification, and deduces that the strict
monoidal structure on sheaves of `𝒪_X`-modules has this tensor product.

## Main results

* `DCAG.TensorSheafDedup.tensorSheaf_eq` and
  `DCAG.TensorSheafDedup.tensorSheafMap_eq_sheafifyMap`: the same after sheafification, for the
  tensor product sheaf and for the induced morphism of tensor product sheaves.

## Implementation notes

The object comparisons are `rfl`: the two presheaves of modules have the same modules of
sections, and their restriction maps are `TensorProduct.lift` of bilinear maps with the same
underlying function. Sheafification preserves the identification because on both sides it is
the sealed `DCAG.SheafOfModules.Tensor.sheafification` over the same sheaf of rings. The
morphism comparisons use `DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map`.

The ringed space is taken at a single universe, `AlgebraicGeometry.RingedSpace.{u, u}`, which is
also the single module universe of Mathlib's monoidal structure on presheaves of modules.

## References

* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [The Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/
@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace DCAG.TensorSheafDedup

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- The morphism of tensor product sheaves induced by `f` and `g` is the sealed sheafification
`DCAG.SheafOfModules.Tensor.sheafification` of the monoidal product of the underlying morphisms
of presheaves of modules. -/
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

end
