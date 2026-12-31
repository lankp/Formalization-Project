/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Transport
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Triangle

/-!
# Derived Hom and derived tensor product

| Module | Content |
| --- | --- |
| `DerivedAdjunction.Basic` | tensor–Hom adjunctions on `D(R)` |
| `DerivedAdjunction.Data` | their comparisons with complexes |
| `DerivedAdjunction.Construction` | the adjunction of `D(R)`, for modules in the universe of `R` |
| `DerivedAdjunction.Transport` | the same for modules in a larger universe |
| `DerivedAdjunction.Triangle` | distinguished triangles in the first variable |

This module adds the map `RHom(L, M) ⊗ᴸ K ⟶ RHom(RHom(K, L), M)`.

## Main results

* `DCAG.DerivedHom.exists_evaluationToIteratedDerivedHom`: the map exists, is natural, and is that
  of complexes for K-flat and K-injective complexes.

## References

* [Stacks Project, Tag 0A67](https://stacks.math.columbia.edu/tag/0A67)
-/

public section

open CategoryTheory MonoidalCategory CochainComplex

universe u

namespace DCAG.DerivedHom

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat R)]

/-- **Stacks 0A67**.  There is a map `RHom(L, M) ⊗ᴸ K ⟶ RHom(RHom(K, L), M)`, natural in all three
variables.  For K-flat `K` and K-injective `L` and `M` it is the map `chainEvaluation` of
complexes. -/
@[stacks 0A67]
theorem exists_evaluationToIteratedDerivedHom :
    let D := derivedHomAdjunction (R := R)
    let e₀ := DCAG.HomComplex.chainEvaluation
    ∃ e : ∀ (K L M : DerivedCategory (ModuleCat R)),
        D.tensor.obj (D.hom.obj (Opposite.op L, M), K) ⟶
          D.hom.obj (Opposite.op (D.hom.obj (Opposite.op K, L)), M),
      (∀ {K K' L M : DerivedCategory (ModuleCat R)} (f : K ⟶ K'),
        D.tensor.map (𝟙 (D.hom.obj (Opposite.op L, M)), f) ≫ e K' L M =
          e K L M ≫ D.hom.map
            ((D.hom.map (f.op, 𝟙 L)).op, 𝟙 M)) ∧
      (∀ {K L L' M : DerivedCategory (ModuleCat R)} (f : L ⟶ L'),
        D.tensor.map (D.hom.map (f.op, 𝟙 M), 𝟙 K) ≫ e K L M =
          e K L' M ≫ D.hom.map
            ((D.hom.map (𝟙 (Opposite.op K), f)).op, 𝟙 M)) ∧
      (∀ {K L M M' : DerivedCategory (ModuleCat R)} (f : M ⟶ M'),
        D.tensor.map (D.hom.map (𝟙 (Opposite.op L), f), 𝟙 K) ≫ e K L M' =
          e K L M ≫ D.hom.map
            (𝟙 (Opposite.op (D.hom.obj (Opposite.op K, L))), f)) ∧
      (∀ (K L M : CochainComplex (ModuleCat R) ℤ) (hK : K.KFlat)
          [L.IsKInjective] [M.IsKInjective],
        D.tensor.map ((D.homIso L M).hom, 𝟙 (DerivedCategory.Q.obj K)) ≫
              (D.tensorIso (HomComplexR R L M) K hK).hom ≫
              DerivedCategory.Q.map (e₀ K L M) ≫
              (D.homIso (HomComplexR R K L) M).inv ≫
              D.hom.map ((D.homIso K L).hom.op, 𝟙 (DerivedCategory.Q.obj M)) =
            e (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
              (DerivedCategory.Q.obj M)) := by
  exact ⟨derivedHomAdjunction.internalCurryMor,
    derivedHomAdjunction.internalCurryMor_naturality_left,
    derivedHomAdjunction.internalCurryMor_naturality_middle,
    derivedHomAdjunction.internalCurryMor_naturality_right,
    fun K L M hK _ _ ↦ (derivedHomAdjunction.internalCurryMor_comparison K L M hK).symm⟩

end DCAG.DerivedHom

end
