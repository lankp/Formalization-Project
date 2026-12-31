/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ClassicalGeneratorOfPerfectComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.TriangulatedEnvelopeInduction

/-!
# A compact generator classically generates a thick subcategory of compact objects

## Main results

* `triangEnvelope_eq_of_le_isCompactObject_of_isWeakTriangulatedGenerator`:
  for a compact object `E` of a triangulated category with direct sums which weakly generates it,
  and a thick subcategory `P` consisting of compact objects and containing the shifts of `E`, the
  triangulated envelope `⟨E⟩` is `P`.

## References

* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{v} D]

/-- Let `D` be a triangulated category with direct sums and `E` a compact object of `D` which is a
weak generator of `D`. Let `P` be a property of objects of `D` which is closed under finite direct
sums, has the two-out-of-three property for distinguished triangles, is closed under direct
summands, holds on every shift of `E`, and holds only on compact objects. Then `P` is the
triangulated envelope `⟨E⟩` of `E`. -/
theorem triangEnvelope_eq_of_le_isCompactObject_of_isWeakTriangulatedGenerator
    (E : D) [IsCompactObject.{v} E] (P : ObjectProperty D)
    (hsum : ∀ K L : D, P K → P L → P (K ⊞ L))
    (hext₁ : ∀ T ∈ distTriang D, P T.obj₂ → P T.obj₃ → P T.obj₁)
    (hext₂ : ∀ T ∈ distTriang D, P T.obj₁ → P T.obj₃ → P T.obj₂)
    (hext₃ : ∀ T ∈ distTriang D, P T.obj₁ → P T.obj₂ → P T.obj₃)
    (hsummand : ∀ K L : D, P (K ⊞ L) → P K ∧ P L)
    (hshift : ∀ n : ℤ, P ((CategoryTheory.shiftFunctor D n).obj E))
    (hcompact : P ≤ IsCompactObject.{v, _, _} (C := D))
    (hgen : (ObjectProperty.singleton E).IsWeakTriangulatedGenerator) :
    (ObjectProperty.singleton E).triangEnvelope = P := by
  refine le_antisymm (triangEnvelope_singleton_le_of_sums_of_extensions_of_summands E P hsum
    hext₁ hext₂ hext₃ hsummand hshift) ?_
  rw [((isWeakTriangulatedGenerator_iff_triangEnvelope_eq_isCompactObject_and_isCompactlyGenerated
    E).1 hgen).1]
  exact hcompact

end CategoryTheory.ObjectProperty
