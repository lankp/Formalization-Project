/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/MonoidalStructureOnPresheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Bifunctor
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Presheaves of modules on a ringed site form a monoidal category

Let `(C, O)` be a ringed site. The presheaves of `O`-modules form a monoidal category, whose tensor
product is formed over each object of `C`, and this tensor product is additive in each variable. The
instances are local, because the commutative ring structure on the sections of the structure sheaf
is a second route to the ring structure that `RingCat` carries.

## Main definitions

* `AlgebraicGeometry.RingedSite.ringSheafSectionsCommRing`: the sections of the structure sheaf form
  a commutative ring.
* `AlgebraicGeometry.RingedSite.presheafOfModulesMonoidalCategory`: the monoidal structure on
  presheaves of `O`-modules.

## Main results

* `AlgebraicGeometry.RingedSite.curriedTensorAdditive`,
  `AlgebraicGeometry.RingedSite.curriedTensorObjAdditive`: the tensor product is additive in each
  variable.

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

/-- The sections of the structure sheaf of a ringed site form a commutative ring. -/
noncomputable local instance ringSheafSectionsCommRing (U : X.Cᵒᵖ) :
    CommRing ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) :=
  inferInstanceAs (CommRing (X.O.obj.obj U))

/-- The presheaves of modules on a ringed site form a monoidal category with the objectwise tensor
product. -/
noncomputable local instance presheafOfModulesMonoidalCategory :
    MonoidalCategory (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.O.obj)

/-- The tensor product of presheaves of modules is additive in the first variable. -/
local instance curriedTensorAdditive :
    (curriedTensor
      (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).Additive where
  map_add {A B f g} := by
    apply NatTrans.ext
    funext C
    ext U : 1
    refine ModuleCat.MonoidalCategory.tensor_ext fun a c ↦ ?_
    change (f.app U a + g.app U a) ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U] c = _
    exact TensorProduct.add_tmul _ _ _

/-- The tensor product of presheaves of modules is additive in the second variable. -/
local instance curriedTensorObjAdditive
    (A : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    ((curriedTensor
      (PresheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).obj A).Additive where
  map_add {B C f g} := by
    ext U : 1
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
    change a ⊗ₜ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U] (f.app U b + g.app U b) = _
    exact TensorProduct.tmul_add _ _ _

/-- The tensor product of presheaves of modules preserves zero morphisms in the first variable. -/
local instance curriedTensorPreservesZeroMorphisms :
    (curriedTensor
      (PresheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

/-- The tensor product of presheaves of modules preserves zero morphisms in the second variable. -/
local instance curriedTensorObjPreservesZeroMorphisms
    (A : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    ((curriedTensor
      (PresheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).obj A).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

end AlgebraicGeometry.RingedSite

end
