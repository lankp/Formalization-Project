/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization

/-!
# The category of K-flat models carries a shift

Let `F : A ⥤ B ⥤ D` be an additive bifunctor between abelian categories whose total complexes exist.
A shift of a complex that is K-flat for `F`, in either variable, is K-flat for `F`.

## Main results

* `CochainComplex.KFlatBifunctor.kFlatObjects_isStableUnderShift`: a shift of a complex which
  is K-flat for `F` is again K-flat for `F`, as an instance of
  `CategoryTheory.ObjectProperty.IsStableUnderShift ℤ`.
* `CochainComplex.KFlatBifunctor.kFlatObjectsLeft_isStableUnderShift`: the same in the left
  variable.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated

noncomputable section

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- A shift of a complex which is K-flat for `F` is again K-flat for `F`.  This is the
`CategoryTheory.ObjectProperty.IsStableUnderShift ℤ` parent of `kFlatObjects_isTriangulated`. -/
instance kFlatObjects_isStableUnderShift :
    (kFlatObjects F).IsStableUnderShift ℤ := by
  have := kFlatObjects_isTriangulated F
  infer_instance

/-- A shift of a complex that is left K-flat for `F` is left K-flat for `F`. -/
instance kFlatObjectsLeft_isStableUnderShift :
    (kFlatObjectsLeft F).IsStableUnderShift ℤ := by
  have := kFlatObjectsLeft_isTriangulated F
  infer_instance

end CochainComplex.KFlatBifunctor

end
