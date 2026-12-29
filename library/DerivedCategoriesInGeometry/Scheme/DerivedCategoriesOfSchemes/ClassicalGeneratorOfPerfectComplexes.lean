/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ClassicalGeneratorOfPerfectComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.TriangulatedEnvelopeInduction
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RetractOfAPerfectObject
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory

/-!
# A perfect generator classically generates the perfect objects

Let `X` be a quasi-compact and quasi-separated scheme and let `G` be a perfect object of `D(𝒪_X)`
which generates `D_QCoh(𝒪_X)`. Then `G` is a *classical* generator of `D_perf(𝒪_X)`: the smallest
strictly full triangulated subcategory of `D_QCoh(𝒪_X)` closed under direct summands and containing
`G` is exactly the subcategory of perfect objects.

## Main results

* `triangEnvelope_eq_of_le_isCompactObject_of_isWeakTriangulatedGenerator`: for a compact object
  `E` of a triangulated category with direct sums which weakly generates it, and a thick
  subcategory `P` consisting of compact objects and containing the shifts of `E`, the triangulated
  envelope `⟨E⟩` is `P`.

## Implementation notes

Everything is read at the locally small derived category
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, so that `D_QCoh(𝒪_X)`, which is
`DCAG.Duality.quasiCoherentDerivedCategory X`, has its morphisms in the universe `u` of the
scheme. [Derived Categories, Tag 09SR] is stated for a category with direct sums indexed by its own
morphism universe, and at `CategoryTheory.HasDerivedCategory.standard` that universe is `u + 1`,
where those direct sums do not exist.

## References

* [The Stacks Project, Remark 36.17.2 (0GEF)](https://stacks.math.columbia.edu/tag/0GEF)
* [The Stacks Project, Lemma 36.3.1 (08DT)](https://stacks.math.columbia.edu/tag/08DT)
* [The Stacks Project, Proposition 36.17.1 (09M1)](https://stacks.math.columbia.edu/tag/09M1)
* [The Stacks Project, Proposition 13.37.6 (09SR)](https://stacks.math.columbia.edu/tag/09SR)
* [The Stacks Project, Lemma 13.5.1 (0ATH)](https://stacks.math.columbia.edu/tag/0ATH)
* [The Stacks Project, Theorem 36.15.3 (09IS)](https://stacks.math.columbia.edu/tag/09IS)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
open scoped ZeroObject

universe v u

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{v} D]

/-- **A compact generator classically generates a thick subcategory of compact objects.** Let `D`
be a triangulated category with direct sums, let `E` be a compact object of `D` which is a weak
generator of `D`, and let `P` be a property of objects of `D` which is closed under finite direct
sums, satisfies the two-out-of-three property for distinguished triangles, is closed under direct
summands, holds on every shift of `E`, and holds only on compact objects. Then `P` is exactly the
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

end
