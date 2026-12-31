/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/MapDerivedCategoryOfALeftFraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualRetract
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Morphisms of complexes and exact functors in the derived category

Let `R : A ⥤ B` be an exact functor between abelian categories, and let `α = Q(γ) ≫ Q(f)⁻¹` be a
morphism of the derived category of `A` written as a left fraction.

## Main results

* `CategoryTheory.Functor.Q_map_eq_of_mapDerivedCategory_map_eq`: if a morphism of complexes `β`
  induces `R(α)`, then `β ≫ R(f)` and `R(γ)` are equal in the derived category of `B`.
* `CategoryTheory.Functor.Q_map_mapHomologicalComplex_eq_of_Q_map_eq`: `R` preserves the equality of
  morphisms of complexes in the derived category.

## Implementation notes

The converse of the first result is `CategoryTheory.Functor.mapDerivedCategory_map_eq_of_Q_eq`.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- Let `α = Q(γ) ≫ Q(f)⁻¹`. If the morphism of complexes `β` induces `R(α)`, then `β ≫ R(f)` and
`R(γ)` are equal in the derived category. -/
theorem CategoryTheory.Functor.Q_map_eq_of_mapDerivedCategory_map_eq {A : Type u₁}
    [Category.{v₁} A] [Abelian A]
    [HasDerivedCategory.{w₁} A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
    [HasDerivedCategory.{w₂} B] (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] {E F G : CochainComplex A ℤ}
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (γ : E ⟶ G) (f : F ⟶ G)
    (hf : IsIso (DerivedCategory.Q.map f))
    (hαfac : α = DerivedCategory.Q.map γ ≫ CategoryTheory.inv (DerivedCategory.Q.map f))
    (β : (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⟶
      (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
    (h : R.mapDerivedCategory.map α ≫ R.mapDerivedCategoryFactors.hom.app F =
      R.mapDerivedCategoryFactors.hom.app E ≫ DerivedCategory.Q.map β) :
    DerivedCategory.Q.map (β ≫ (R.mapHomologicalComplex (ComplexShape.up ℤ)).map f) =
      DerivedCategory.Q.map ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map γ) := by
  have hiso : IsIso (R.mapDerivedCategoryFactors.hom.app E) := inferInstance
  have hαf : α ≫ DerivedCategory.Q.map f = DerivedCategory.Q.map γ := by
    rw [hαfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hnatf := R.mapDerivedCategoryFactors_hom_naturality f
  have hnatγ := R.mapDerivedCategoryFactors_hom_naturality γ
  refine (cancel_epi (R.mapDerivedCategoryFactors.hom.app E)).1 ?_
  rw [DerivedCategory.Q.map_comp, ← Category.assoc, ← h, Category.assoc, ← hnatf,
    ← Category.assoc, ← R.mapDerivedCategory.map_comp, hαf, hnatγ]

/-- If two morphisms of complexes are equal in the derived category, then so are their images under
an exact functor. -/
theorem CategoryTheory.Functor.Q_map_mapHomologicalComplex_eq_of_Q_map_eq {A : Type u₁}
    [Category.{v₁} A] [Abelian A]
    [HasDerivedCategory.{w₁} A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
    [HasDerivedCategory.{w₂} B] (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] {P P' : CochainComplex A ℤ} {x y : P ⟶ P'}
    (h : DerivedCategory.Q.map x = DerivedCategory.Q.map y) :
    DerivedCategory.Q.map ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map x) =
      DerivedCategory.Q.map ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map y) := by
  have hiso : IsIso (R.mapDerivedCategoryFactors.hom.app P) := inferInstance
  have hx := R.mapDerivedCategoryFactors_hom_naturality x
  have hy := R.mapDerivedCategoryFactors_hom_naturality y
  refine (cancel_epi (R.mapDerivedCategoryFactors.hom.app P)).1 ?_
  rw [← hx, ← hy, h]
