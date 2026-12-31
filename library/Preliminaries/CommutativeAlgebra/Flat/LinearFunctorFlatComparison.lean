/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LinearFunctorFlatComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.LazardDevissage

/-!
# Linear functors on flat modules

Let `Φ : ModuleCat A ⥤ ModuleCat A` be an `A`-linear functor that preserves filtered colimits. The
natural map `Φ(A) ⊗_A M ⟶ Φ(M)`, `x ⊗ m ↦ Φ(a ↦ a • m)(x)`, is an isomorphism for flat `M`.

## Main definitions

* `DCAG.FlatDevissage.spanHom`: the map `A ⟶ M`, `a ↦ a • m`, for `m ∈ M`.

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
