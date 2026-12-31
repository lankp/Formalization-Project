/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedChangeOfRingsAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.MoreOnAlgebra.ExtendScalars.KFlat
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived extension and restriction of scalars are adjoint

Let `f : R →+* A` be a homomorphism of commutative rings.  Derived extension of scalars
`D(R) ⥤ D(A)` is left adjoint to restriction of scalars `D(A) ⥤ D(R)`.  On complexes the unit and
the counit are those of extension and restriction of scalars.

The adjunction is that of a left derived functor of a left adjoint and a right derived functor of
its right adjoint: both remain derived functors after composition with the other.  Every left
derived functor of extension of scalars is allowed, and every model of the derived categories.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction`: the adjunction.

## Main results

* `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_counit_app`,
  `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_unit_app`: the counit
  and the unit on complexes.
* `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_unit_app_eq_of_kFlat`:
  the unit on K-flat complexes, where the comparison is invertible.

## References

* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public noncomputable section

open CategoryTheory

universe uR uA uM wR wA

namespace CochainComplex.DerivedExtensionScalars

attribute [local instance] ModuleCat.additive_extendScalars

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  [HasDerivedCategory.{wR} (ModuleCat.{max uR uA uM} R)]
  [HasDerivedCategory.{wA} (ModuleCat.{max uR uA uM} A)]
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

/-- Restriction of scalars is exact, so it is its own right derived functor. -/
lemma isRightDerivedFunctor_restrictScalars :
    (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.IsRightDerivedFunctor
      (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategoryFactors.inv
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} A) (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ _

/-- The composite of restriction of scalars with any functor is a right derived functor. -/
lemma isRightDerivedFunctor_restrictScalars_comp :
    ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory ⋙ F).IsRightDerivedFunctor
      (Functor.whiskerRight
        (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategoryFactors.inv F ≫
          (Functor.associator _ _ _).hom)
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} A) (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategoryFactors F)

/-- Derived extension of scalars followed by restriction of scalars is a left derived functor. -/
lemma isLeftDerivedFunctor_comp_restrictScalars :
    (F ⋙ (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight comparison
        (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory)
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ)) :=
  have : F.IsLeftDerivedFunctor (F := extendScalarsLarge.{uM, uR, uA} f ⋙ DerivedCategory.Q)
    comparison (HomologicalComplex.quasiIso _ _) := ‹_›
  DerivedTensor.KFlatDerived.isLeftDerivedFunctor_extension_postcomp.{uR, uA, uM} f F comparison _

/-- **Stacks 0GMT**.  Derived extension of scalars is left adjoint to restriction of scalars.  The
functor `F` is any left derived functor of extension of scalars. -/
@[stacks 0GMT]
def derivedExtensionScalarsAdjunction :
    F ⊣ (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory :=
  haveI := isRightDerivedFunctor_restrictScalars.{uR, uA, uM} f
  haveI := isRightDerivedFunctor_restrictScalars_comp.{uR, uA, uM} f F
  haveI := isLeftDerivedFunctor_comp_restrictScalars.{uR, uA, uM} f F comparison
  ((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
    (.up ℤ)).derived (HomologicalComplex.quasiIso _ _) (HomologicalComplex.quasiIso _ _) comparison
      (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategoryFactors.inv

/-- On a complex, the counit is that of extension and restriction of scalars. -/
theorem derivedExtensionScalarsAdjunction_counit_app
    (X : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ) :
    F.map ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA}
          f).mapDerivedCategoryFactors.inv.app X) ≫
        (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).counit.app
          (DerivedCategory.Q.obj X) =
      comparison.app (((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X) ≫
        DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).counit.app X) :=
  have := isRightDerivedFunctor_restrictScalars.{uR, uA, uM} f
  have := isRightDerivedFunctor_restrictScalars_comp.{uR, uA, uM} f F
  ((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
    (.up ℤ)).derivedε_fac_app (HomologicalComplex.quasiIso _ _) comparison _ X

/-- `derivedExtensionScalarsAdjunction_counit_app` solved for the counit. -/
theorem derivedExtensionScalarsAdjunction_counit_app_eq
    (X : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ) :
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).counit.app
        (DerivedCategory.Q.obj X) =
      F.map ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA}
          f).mapDerivedCategoryFactors.hom.app X) ≫
        comparison.app (((ModuleCat.restrictScalars.{max uR uA uM, uR, uA}
            f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
          DerivedCategory.Q.map
            (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).counit.app X) := by
  rw [← derivedExtensionScalarsAdjunction_counit_app.{uR, uA, uM} f F comparison X,
    ← Category.assoc, ← F.map_comp, Iso.hom_inv_id_app, F.map_id, Category.id_comp]

/-- On a complex, the unit is that of extension and restriction of scalars. -/
theorem derivedExtensionScalarsAdjunction_unit_app
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
          (DerivedCategory.Q.obj X) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
          (comparison.app X) =
      DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app X) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
          (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X) :=
  have := isLeftDerivedFunctor_comp_restrictScalars.{uR, uA, uM} f F comparison
  ((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
    (.up ℤ)).derivedη_fac_app (HomologicalComplex.quasiIso _ _) comparison _ X

/-- `derivedExtensionScalarsAdjunction_unit_app` solved for the unit, where the comparison is
invertible. -/
theorem derivedExtensionScalarsAdjunction_unit_app_eq
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) [IsIso (comparison.app X)] :
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
        (DerivedCategory.Q.obj X) =
      DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app X) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
            (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X) ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
            (inv (comparison.app X)) := by
  rw [← Category.assoc,
    ← derivedExtensionScalarsAdjunction_unit_app.{uR, uA, uM} f F comparison X,
    Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- The comparison of a left derived functor of extension of scalars is invertible on K-flat
complexes. -/
theorem isIso_comparison_app_of_kFlat (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hX : CochainComplex.KFlat.{uR, max uM uA} X) : IsIso (comparison.app X) :=
  have : F.IsLeftDerivedFunctor (F := extendScalarsLarge.{uM, uR, uA} f ⋙ DerivedCategory.Q)
    comparison (HomologicalComplex.quasiIso _ _) := ‹_›
  DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{uR, uA, uM} f F comparison X hX

/-- `derivedExtensionScalarsAdjunction_unit_app` solved for the unit on a K-flat complex. -/
theorem derivedExtensionScalarsAdjunction_unit_app_eq_of_kFlat
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hX : CochainComplex.KFlat.{uR, max uM uA} X) :
    letI : IsIso (comparison.app X) :=
      isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison X hX
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
        (DerivedCategory.Q.obj X) =
      DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).unit.app X) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
            (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X) ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
            (inv (comparison.app X)) :=
  have := isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison X hX
  derivedExtensionScalarsAdjunction_unit_app_eq.{uR, uA, uM} f F comparison X

end CochainComplex.DerivedExtensionScalars

end
