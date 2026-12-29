/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LinearFunctorFlatComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.CommutativeAlgebra.Flat.LazardDevissage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# An `A`-linear endofunctor of `A`-modules is tensoring, on flat modules

Let `A` be a commutative ring and let `Φ : ModuleCat.{u} A ⥤ ModuleCat.{u} A` be an additive
`A`-linear functor which preserves filtered colimits.  There is a canonical map

`Φ(A) ⊗_A M ⟶ Φ(M)`,

natural in `M`, sending `x ⊗ m` to `Φ(a ↦ a • m)(x)`.  It is an isomorphism whenever `M` is
**flat** over `A`.

This is the abstract content of the proof of **Stacks 073K, part (2)**: for a cartesian square
of algebraic spaces over affine bases `Y = Spec A` and `Y' = Spec B` with `g` flat, the
comparison map `H^i(X, ℱ) ⊗_A B ⟶ H^i(X', ℱ')` that part (2) asserts to be invertible is the
component at `B` of such a map, and `B` is flat over `A`.  No weakening of the hypotheses of
073K is involved: the only property of `B` that enters is its flatness, which is the source's
hypothesis on `g`.

## Main definitions

* `DCAG.FlatDevissage.spanHom`: the morphism `A ⟶ M` of `A`-modules determined by an element
  of `M`, that is `a ↦ a • m`.

## Implementation notes

`A`-linearity of `Φ` — `CategoryTheory.Functor.Linear A Φ` — is what makes the formula
`x ⊗ m ↦ Φ(spanHom m)(x)` additive and homogeneous in `m`: `spanHom (a • m) = a • spanHom m`, and
an `A`-linear functor turns that scalar out of `Φ.map`.  Additivity alone does not suffice, and
the formula is not well defined on the tensor product without it.

Preservation of filtered colimits is required of `Φ` only; the other functor in the dévissage is
`tensorLeft (Φ.obj A)`, which preserves *all* colimits because `ModuleCat.{u} A` is monoidal
closed (`CategoryTheory.MonoidalClosed`), and is additive because the monoidal structure is
preadditive.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 058G](https://stacks.math.columbia.edu/tag/058G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace DCAG.FlatDevissage

universe u

variable {A : Type u} [CommRing A]

/-- The morphism `A ⟶ M` of `A`-modules determined by an element `m` of `M`: it sends `a` to
`a • m`, so `1` to `m`.  Every morphism out of the free module of rank one is of this form. -/
def spanHom {M : ModuleCat.{u} A} (m : M) : unitModule A ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton A M m)

/-- `spanHom m` sends `a` to `a • m`. -/
@[simp]
theorem spanHom_apply {M : ModuleCat.{u} A} (m : M) (a : A) : (spanHom m).hom a = a • m := rfl

/-- Postcomposing `spanHom m` with a morphism `u` gives `spanHom (u m)`. -/
theorem spanHom_comp {M N : ModuleCat.{u} A} (m : M) (u : M ⟶ N) :
    spanHom m ≫ u = spanHom (u.hom m) := by
  ext
  simp [spanHom]

/-- `spanHom` is homogeneous: `spanHom (a • m) = a • spanHom m`. -/
theorem spanHom_smul {M : ModuleCat.{u} A} (a : A) (m : M) :
    spanHom (a • m) = a • spanHom (M := M) m := by
  ext
  simp [spanHom]

/-- `spanHom` is additive in the element. -/
theorem spanHom_add {M : ModuleCat.{u} A} (m n : M) :
    spanHom (m + n) = spanHom (M := M) m + spanHom (M := M) n := by
  ext
  simp [spanHom, smul_add]

/-- `spanHom` at the free module of rank one is multiplication, that is a scalar multiple of the
identity. -/
theorem spanHom_unit (a : A) : spanHom (M := unitModule A) a = a • 𝟙 (unitModule A) := by
  ext
  simp [spanHom, smul_eq_mul, mul_comm]

end DCAG.FlatDevissage

end
