/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/CoherentUniformBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.PerfectTriangulated
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCategoryOverField.Decomposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.QuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.BoxTransform
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.ScalarTwist
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.GlobalInvertible
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.DerivedCategories.ExactFunctorBoundedOperations
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk

/-!
# Pullback followed by a tensor product, and finite sums of shifts

The functor `V ↦ L f^*V ⊗^𝐋 B` is exact, and takes a finite sum of shifts of `𝒪_{Spec k}` to a
finite sum of shifts of `B`.

## Main definitions

* `AlgebraicGeometry.pullbackTwist`: the functor `V ↦ L f^*V ⊗^𝐋 B`.
* `AlgebraicGeometry.shiftSums`: the property `smd(add(B[a, b]))`.

## Main results

* `AlgebraicGeometry.pullbackTwist_mem_shiftSums`: `L f^*(-) ⊗^𝐋 B` carries
  `smd(add(𝒪_{Spec k}[a, b]))` into `smd(add(B[a, b]))`.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 0FZ8](https://stacks.math.columbia.edu/tag/0FZ8)
* [Stacks Project, Tag 0FZ7](https://stacks.math.columbia.edu/tag/0FZ7)
* [Stacks Project, Tag 0FX5](https://stacks.math.columbia.edu/tag/0FX5)
* [Stacks Project, Tag 0FX8](https://stacks.math.columbia.edu/tag/0FX8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedTensor)
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### The exact functor -/

section Twist

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- `V ↦ L f^*V ⊗^𝐋 B`, from `D(𝒪_S)` to `D(𝒪_X)`. -/
abbrev pullbackTwist (B : DerivedCategory X.Modules) :
    DerivedCategory S.Modules ⥤ DerivedCategory X.Modules :=
  derivedPullback f ⋙ (derivedTensor X).flip.obj B

/-- `L f^*𝒪_S[0] ⊗^𝐋 B ≅ B`. -/
def pullbackTwistUnitIso (B : DerivedCategory X.Modules) :
    (pullbackTwist f B).obj ((DerivedCategory.singleFunctor S.Modules 0).obj
      (SheafOfModules.unit S.ringCatSheaf)) ≅ B :=
  (unitTwistIso f).app B

end Twist

/-! ### The transform of an external tensor product -/

section Box

/-- `smd(add(B[a, b]))`: direct summands of finite direct sums of the objects `B[-p]`,
`p ∈ [a, b]`. -/
abbrev shiftSums {C : Type*} [Category C] [HasShift C ℤ] (B : C) (a b : ℤ) : ObjectProperty C :=
  (⨆ p ∈ Set.Icc a b, (ObjectProperty.singleton B).isoClosure.shift p
    ).binaryProductsClosure.retractClosure

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- `L f^*(-) ⊗^𝐋 B` carries `smd(add(𝒪_{Spec k}[a, b]))` into `smd(add(B[a, b]))`, being an
exact functor taking `𝒪_{Spec k}[0]` to `B` ([Stacks, Tag 0FX5] with no extension). -/
theorem pullbackTwist_mem_shiftSums (B : DerivedCategory X.Modules) {a b : ℤ}
    {V : DerivedCategory (Spec (.of k)).Modules} (hV : specFieldSums k a b V) :
    shiftSums B a b ((pullbackTwist f B).obj V) := by
  have h :=
    DCAG.TriangulatedGenerators.retractClosure_extensionProductIter_biSup_shift_inverseImage_of_le
      (pullbackTwist f B) (P := ObjectProperty.singleton
        ((DerivedCategory.singleFunctor (Spec (.of k)).Modules 0).obj
          (SheafOfModules.unit (Spec (.of k)).ringCatSheaf)))
      (Q := (ObjectProperty.singleton B).isoClosure)
      (fun Z hZ ↦ by
        obtain rfl := (ObjectProperty.singleton_iff _ _).1 hZ
        exact ⟨B, (ObjectProperty.singleton_iff _ _).2 rfl, ⟨pullbackTwistUnitIso f B⟩⟩) a b 0
  simp only [extensionProductIter_zero, isoClosure_eq_self] at h
  exact h _ hV

end Box

end AlgebraicGeometry
