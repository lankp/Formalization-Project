/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/CoextendRestrictComparison/HomologyExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext

/-!
# Morphisms from a module in degree `q` as extensions

Let `C` be an abelian category, `M` an object and `K` an object of `D(C)`. The morphisms `M[-q] ⟶ K`
from `M` in degree `q` are the elements of `Ext^q(M, K)`.

## Main definitions

* `Dualizing.extFromSingleEquiv`: the linear isomorphism `Hom(M[-q], K) ≃ Ext^q(M, K)`.

## References

* [Stacks Project, Tag 0A71](https://stacks.math.columbia.edu/tag/0A71)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe wA

namespace Dualizing

noncomputable section

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{wA} C]
  (R : Type*) [Ring R] [Linear R C] (q : ℤ) (M : C) (K : DerivedCategory C)

/-- The shift by `q` identifies the morphisms to `K` from `M` in degree `q` with `Ext^q(M, K)`. -/
def extFromSingleEquiv :
    ((DerivedCategory.singleFunctor C q).obj M ⟶ K) ≃ₗ[R]
      DerivedCategory.Ext ((DerivedCategory.singleFunctor C 0).obj M) K q :=
  LinearEquiv.ofBijective
    { toFun := fun g ↦ ((DerivedCategory.singleFunctors C).shiftIso q 0 q (by simp)).inv.app M ≫
        (shiftFunctor (DerivedCategory C) q).map g
      map_add' := fun g h ↦ by
        simp only [CategoryTheory.Functor.map_add, Preadditive.comp_add]
      map_smul' := fun r g ↦ by
        simp only [Functor.map_smul, Linear.comp_smul, RingHom.id_apply] }
    (Function.Bijective.comp
      (f := fun g ↦ (shiftFunctor (DerivedCategory C) q).map g)
      (g := fun h ↦ ((DerivedCategory.singleFunctors C).shiftIso q 0 q (by simp)).inv.app M ≫ h)
      (Iso.homFromEquiv
        (((DerivedCategory.singleFunctors C).shiftIso q 0 q (by simp)).app M)).bijective
      ⟨Functor.map_injective _, Functor.map_surjective _⟩)

/-- The value of `extFromSingleEquiv` at `g` is the shift of `g`, after the isomorphism of the shift
of `M` in degree `q` with `M` in degree zero. -/
@[simp]
lemma extFromSingleEquiv_apply (g : (DerivedCategory.singleFunctor C q).obj M ⟶ K) :
    extFromSingleEquiv R q M K g =
      ((DerivedCategory.singleFunctors C).shiftIso q 0 q (by simp)).inv.app M ≫
        (shiftFunctor (DerivedCategory C) q).map g :=
  rfl

end

end Dualizing
