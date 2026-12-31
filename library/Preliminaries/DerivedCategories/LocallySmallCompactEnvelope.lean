/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/LocallySmallCompactEnvelope.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.LocallySmallClassicalGenerator
public import Preliminaries.DerivedCategories.LocallySmallTransport

/-!
# The triangulated envelope of an object and triangulated functors

## Main results

* `CategoryTheory.Pretriangulated.triangEnvelope_singleton_le_inverseImage`: a triangulated functor
  `F` maps the triangulated envelope of an object `E` to the one of `F(E)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.ObjectProperty

universe w v u

namespace CategoryTheory.Pretriangulated

/-- A triangulated functor `F` maps the triangulated envelope of an object `E` to the one of
`F(E)`. -/
theorem triangEnvelope_singleton_le_inverseImage {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [IsTriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (E : C) :
    (ObjectProperty.singleton E).triangEnvelope ≤
      ((ObjectProperty.singleton (F.obj E)).triangEnvelope).inverseImage F := by
  have := isStableUnderRetracts_inverseImage
    ((ObjectProperty.singleton (F.obj E)).triangEnvelope) F
  rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
  exact ObjectProperty.le_triangEnvelope _ _ (by simp)

end CategoryTheory.Pretriangulated

end
