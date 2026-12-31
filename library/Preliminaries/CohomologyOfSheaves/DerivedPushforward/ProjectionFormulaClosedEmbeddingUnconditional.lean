/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
ProjectionFormulaClosedEmbeddingUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbedding
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# The support of a derived tensor product

Let `X` be a ringed space and `T` a subset of `X`. An object of `D(O_X)` has cohomology supported on
`T` if and only if its derived stalks outside `T` are zero. Hence if `K` has this property, then so
does `K ⊗^L L` for every `L`.

## Main results

* `AlgebraicGeometry.cohomologySupportedOn_iff_forall_isZero_derivedStalk`: the criterion.
* `DCAG.SheafOfModules.DerivedTensorStalk.cohomologySupportedOn_derivedTensor_of_left`: the
  statement on tensor products.

## References

* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u d

/-! ### Vanishing in the derived category -/

namespace CategoryTheory.DerivedCategory

/-- An object of the unbounded derived category with no cohomology is a zero object. -/
lemma isZero_of_forall_isZero_homology {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {E : DerivedCategory C}
    (h : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor C n).obj E)) : IsZero E := by
  have hiso : IsIso (0 : E ⟶ E) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    rw [Functor.map_zero]
    exact ⟨0, by simp [((IsZero.iff_id_eq_zero _).1 (h n))],
      by simp [((IsZero.iff_id_eq_zero _).1 (h n))]⟩
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : E ⟶ E), zero_comp]

end CategoryTheory.DerivedCategory

/-! ### Support and derived stalks -/

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- An object of `D(O_X)` has cohomology sheaves supported on `T` if and only if its derived stalks
at the points outside `T` are zero. -/
theorem cohomologySupportedOn_iff_forall_isZero_derivedStalk (T : Set X)
    (E : DerivedCategory (SheafOfModules.{u} O)) :
    CohomologySupportedOn O T E ↔ ∀ y : X, y ∉ T →
      IsZero ((SheafOfModules.stalkFunctor O y).mapDerivedCategory.obj E) := by
  refine ⟨fun hE y hy ↦ ?_, fun hE n y hy ↦ ?_⟩
  · refine DerivedCategory.isZero_of_forall_isZero_homology fun n ↦ ?_
    refine IsZero.of_iso ?_ (((SheafOfModules.stalkFunctor O y).mapDerivedCategoryHomologyIso
      n).app E)
    exact (SheafOfModules.isZero_stalkFunctor_obj_iff O y _).2 (hE n y hy)
  · rw [← SheafOfModules.isZero_stalkFunctor_obj_iff O y]
    exact IsZero.of_iso (Functor.map_isZero (DerivedCategory.homologyFunctor _ n) (hE y hy))
      (((SheafOfModules.stalkFunctor O y).mapDerivedCategoryHomologyIso n).app E).symm

end AlgebraicGeometry

/-! ### Support of derived tensor products -/

namespace DCAG.SheafOfModules.DerivedTensorStalk

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)



/-- If `K` is a zero object of `D(Λ)`, then so is `K ⊗^L L`. -/
lemma isZero_derivedTensor_of_isZero_left {Λ : Type u} [CommRing Λ]
    (T : CochainComplex.DerivedTensor.DerivedTensorProduct Λ)
    (A B : TorAmplitudeTriangle.DerivedCat Λ) (hA : IsZero A) :
    IsZero ((T.tensor.obj A).obj B) := by
  let _ := T.commShift_left B
  let _ := T.exact_left B
  exact Functor.map_isZero (T.tensor.flip.obj B) hA

/-- If `K` has cohomology sheaves supported on `T`, then so does `K ⊗^L L`. -/
theorem cohomologySupportedOn_derivedTensor_of_left (T : Set X)
    (A K : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R))
    (hA : AlgebraicGeometry.CohomologySupportedOn
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) T A) :
    letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
      inferInstance
    AlgebraicGeometry.CohomologySupportedOn
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) T
      (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor R).obj A).obj K) := by
  let : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  rw [AlgebraicGeometry.cohomologySupportedOn_iff_forall_isZero_derivedStalk]
  intro y hy
  let : (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y).Additive :=
    AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  let : Limits.PreservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y) :=
    AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  let : Limits.PreservesColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y) :=
    AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  refine IsZero.of_iso ?_ (derivedStalkTensorIso R y A K).symm
  exact isZero_derivedTensor_of_isZero_left
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _) _ _
    ((AlgebraicGeometry.cohomologySupportedOn_iff_forall_isZero_derivedStalk _ T A).1 hA y hy)

end DCAG.SheafOfModules.DerivedTensorStalk

end
