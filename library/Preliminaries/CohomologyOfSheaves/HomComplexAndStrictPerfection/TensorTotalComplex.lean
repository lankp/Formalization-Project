/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HomComplexAndStrictPerfection/TensorTotalComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Homology.Bifunctor
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso

/-!
# The total tensor product of complexes of modules on a ringed space

Let `(X, O_X)` be a ringed space. The tensor product of two complexes `A` and `B` of
`O_X`-modules is the degreewise sheafification of the total complex of the tensor-product double
complex of the underlying complexes of presheaves of modules. Since sheafification preserves
direct sums, this is also the total complex of the sheaf tensor-product double complex; its
differential on bidegree `(t, r)` is `d₁ + (-1)^t d₂`, and neither boundedness nor finiteness
of the complexes is required.

This file records that complex, its functoriality, the local pure tensors that generate it, and
the vocabulary needed to specify a morphism out of it by its effect on those pure tensors: the
evaluation of a local section of an internal Hom complex on a local section of its source, and
the structure `DCAG.SheafOfModules.EvaluationConstruction` of [Stacks, Tag 0A8P].

## Implementation notes

The sign in `EvaluationConstruction.evaluate_tmul` is `(-1)^(r + (-a) * r)` with `a = r + s`,
where `t`, `r` and `s` are the degrees of the outer Hom section, of the section of `K` and of
the inner Hom section. It is the sign of the direct construction of [Stacks, Tag 0A60], to
which the proof of [Stacks, Tag 0A8P] refers.

The monoidal structure on presheaves of modules over the structure sheaf is Mathlib's, but
instance search cannot see it through the definition of `DCAG.structureSheaf`, which composes
with the forgetful functor to `RingCat`; the instances below name it for that spelling. They
are stated as the corresponding Mathlib terms, so there is only one monoidal structure in play.

## References

* [Stacks Project, Tag 0A8P](https://stacks.math.columbia.edu/tag/0A8P)
* [Stacks Project, Tag 0A60](https://stacks.math.columbia.edu/tag/0A60)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- The sections of the structure sheaf of rings over an open set form a commutative ring,
since they are the sections of a sheaf of commutative rings. -/
noncomputable instance commRing_structureSheaf_obj (U : (Opens X)ᵒᵖ) :
    CommRing ((structureSheaf Rc).obj.obj U) :=
  inferInstanceAs (CommRing (Rc.obj.obj U))

/-- The monoidal structure on presheaves of modules over the structure sheaf of rings. -/
noncomputable instance monoidalCategory_presheafOfModules :
    MonoidalCategory (PresheafOfModules.{u} (structureSheaf Rc).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := Rc.obj)

/-- The tensor product of presheaves of modules is additive in its first variable. -/
instance curriedTensor_additive :
    (curriedTensor (PresheafOfModules.{u} (structureSheaf Rc).obj)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext C
    ext U : 1
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    exact TensorProduct.add_tmul _ _ _

/-- The tensor product of presheaves of modules is additive in its second variable. -/
instance curriedTensor_obj_additive (A : PresheafOfModules.{u} (structureSheaf Rc).obj) :
    ((curriedTensor (PresheafOfModules.{u} (structureSheaf Rc).obj)).obj A).Additive where
  map_add := by
    intro B C f g
    ext U : 1
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    exact TensorProduct.tmul_add _ _ _

end DCAG.SheafOfModules

end
