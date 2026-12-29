/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomStrength.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The strength of an internal-hom adjunction

For an adjunction `- ⊗ M ⊣ H` in a monoidal category `C` and objects `K`, `L` of `C`, the
*strength* is the morphism `K ⊗ H(L) ⟶ H(K ⊗ L)` adjoint to the associator followed by `K ⊗ -`
of the counit. It is the diagonal morphism of [Stacks, Tag 0BYS] in its purely
adjunction-theoretic form.

## Main results

* `CategoryTheory.MonoidalCategory.internalHomStrength`: the strength `K ⊗ H(L) ⟶ H(K ⊗ L)`.

## Implementation notes

`DCAG.DerivedTensorHomDiagonal` in `StacksFrontier/Homology/HomComplex/Evaluation/TensorHom.lean`
carries a private copy of this construction for its own use; this module is the public one.

## References

* [Stacks Project, Tag 0BYS](https://stacks.math.columbia.edu/tag/0BYS)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- **The strength of an internal-hom adjunction.**  For an adjunction `- ⊗ M ⊣ H` in a
monoidal category, the morphism `K ⊗ H(L) ⟶ H(K ⊗ L)` adjoint to the associator followed by
`K ⊗ -` of the counit.  This is the diagonal morphism of [Stacks, Tag 0BYS] in its purely
adjunction-theoretic form. -/
noncomputable def internalHomStrength {M : C} {H : C ⥤ C} (a : tensorRight M ⊣ H) (K L : C) :
    K ⊗ H.obj L ⟶ H.obj (K ⊗ L) :=
  a.homEquiv _ _ ((α_ K (H.obj L) M).hom ≫ K ◁ a.counit.app L)

end CategoryTheory.MonoidalCategory

end
