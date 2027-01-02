/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedTensorTriangulated.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidalUnitors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensorExact
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration

/-!
# Derived pullback on `D_QCoh` is an exact functor

For a morphism `f : X ⟶ Y` of schemes the restriction of the derived pullback `Lf^*` to `D_QCoh`,
at the locally small model, commutes with the shift and is exact. Hence so is `K ↦ Lf^*K ⊗ᴸ M`,
since `- ⊗ᴸ M` is exact on `D_QCoh(𝒪_X)`.

## Main results

* `DCAG.Duality.instCommShiftQuasiCoherentDerivedPullback`,
  `DCAG.Duality.isTriangulated_quasiCoherentDerivedPullback`: `Lf^*` on `D_QCoh`.
* `DCAG.Duality.isTriangulated_quasiCoherentDerivedPullback_comp_tensor`: `Lf^*(-) ⊗ᴸ M`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.Duality

/-! ### Derived pullback -/

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hpull : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPullback f).obj K.obj)).IsQuasicoherent)

/-- The restriction of `Lf^*` to `D_QCoh` commutes with the shift: `Lf^*` does on `D(𝒪)`, being left
adjoint to `Rf_*`, and `D_QCoh` is stable under the shift. -/
instance instCommShiftQuasiCoherentDerivedPullback :
    (quasiCoherentDerivedPullback f hpull).CommShift ℤ :=
  letI := (derivedAdjunction f).leftAdjointCommShift ℤ
  Functor.CommShift.ofComp (quasiCoherentDerivedPullbackCompιIso f hpull) ℤ

/-- The restriction of `Lf^*` to `D_QCoh` is exact: `Lf^*` is exact on `D(𝒪)`, being left adjoint to
the exact functor `Rf_*`, and `D_QCoh` is a triangulated subcategory on either side. -/
instance isTriangulated_quasiCoherentDerivedPullback :
    (quasiCoherentDerivedPullback f hpull).IsTriangulated := by
  let := (derivedAdjunction f).leftAdjointCommShift ℤ
  let := (derivedAdjunction f).commShift_of_rightAdjoint ℤ
  have : (derivedPullback f).IsTriangulated := (derivedAdjunction f).isTriangulated_leftAdjoint
  have : NatTrans.CommShift (quasiCoherentDerivedPullbackCompιIso f hpull).hom ℤ :=
    Functor.CommShift.ofComp_compatibility (quasiCoherentDerivedPullbackCompιIso f hpull) ℤ
  exact (Functor.isTriangulated_iff_comp_right (quasiCoherentDerivedPullbackCompιIso f hpull)).2
    inferInstance

/-- `K ↦ Lf^*K ⊗ᴸ M` is exact on `D_QCoh`, as a composite of exact functors. -/
instance isTriangulated_quasiCoherentDerivedPullback_comp_tensor
    (M : quasiCoherentDerivedCategory X) :
    (quasiCoherentDerivedPullback f hpull ⋙
      (quasiCoherentDerivedTensor X).flip.obj M).IsTriangulated :=
  Functor.IsTriangulated.instComp (F := quasiCoherentDerivedPullback f hpull)
    (G := (quasiCoherentDerivedTensor X).flip.obj M)

end Pullback

end DCAG.Duality
