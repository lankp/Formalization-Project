/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/EssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TildeFactorization
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds

/-!
# The essential image of `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` on an affine scheme

Let `X = Spec A`.  Every object of `D(𝒪_X)` with quasi-coherent cohomology sheaves lies in the
essential image of `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)`, and hence is the image of an object of `D(A)` under
`M ↦ M^~`.  This is the essential surjectivity in [Stacks, Tag 06Z0].

## Main results

* `DCAG.DerivedQCoh.essImage_derivedQCohι_of_isDQCoh`: the essential image contains `D_QCoh(𝒪_X)`.
* `DCAG.DerivedQCoh.exists_iso_derivedTildeEquiv_obj_of_isDQCoh`: every object of `D_QCoh(𝒪_X)`
  comes from `D(A)`.

## Implementation notes

The derived category of `𝒪_X`-modules is the standard model, in which the counit `RΓ(X, E)^~ ⟶ E` is
known to be an isomorphism.  The categories `X.Modules` and `SheafOfModules X.ringCatSheaf` are
definitionally equal, but instances are found for each separately; `hasDerivedCategoryRingCatSheaf`
carries a model from one to the other.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry

universe w w' u

namespace DCAG.DerivedQCoh

/-- The derived category of the modules on a scheme `X`, as a derived category of
`SheafOfModules X.ringCatSheaf`. -/
@[instance_reducible]
def hasDerivedCategoryRingCatSheaf (X : Scheme.{u}) (h : HasDerivedCategory.{w} X.Modules) :
    HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf) := h

/-! ### The essential image on an affine scheme -/

section Affine

variable (A : CommRingCat.{u})
  [HasDerivedCategory.{w'}
    (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).FullSubcategory]

/-- The standard derived category of `𝒪_{Spec A}`-modules, as a derived category of
`SheafOfModules (Spec A).ringCatSheaf`. -/
@[instance_reducible]
def standardHasDerivedCategorySpecModules :
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (Spec A).ringCatSheaf) :=
  hasDerivedCategoryRingCatSheaf (Spec A) (HasDerivedCategory.standard _)

/-- **For `X = Spec A` every object of `D(𝒪_X)` with quasi-coherent cohomology sheaves lies in the
essential image of `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)`** (part of [Stacks, Tag 06Z0]). -/
theorem essImage_derivedQCohι_of_isDQCoh :
    let _inst : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (Spec A).ringCatSheaf) :=
      standardHasDerivedCategorySpecModules A
    ∀ E : DerivedCategory (SheafOfModules.{u} (Spec A).ringCatSheaf),
      IsDQCoh (R := (Spec A).ringCatSheaf) E → (derivedQCohι A).essImage E := by
  intro _inst E hE
  let _instSpec : HasDerivedCategory.{u + 1} (Spec A).Modules := HasDerivedCategory.standard _
  have hiso : IsIso ((derivedTildeGlobalSectionsAdjunction A).val.counit.app E) :=
    AlgebraicGeometry.isIso_derivedTildeGlobalSectionsAdjunction_counit_app A ⟨E, hE⟩
  refine ⟨(derivedTildeEquiv A).functor.obj
    ((derivedGlobalSectionsOver (𝟙 (Spec A))).obj E), ⟨?_⟩⟩
  exact (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso (tildeEquiv (R := A)).functor
      (ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf))).symm.app
      ((derivedGlobalSectionsOver (𝟙 (Spec A))).obj E) ≪≫
    ((AlgebraicGeometry.derivedTildeCompι A).app
      ((derivedGlobalSectionsOver (𝟙 (Spec A))).obj E)).symm ≪≫
    @asIso _ _ _ _ _ hiso

variable [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]

/-- **Every object of `D_QCoh(𝒪_{Spec A})` is the image of an object of `D(A)` under `M ↦ M^~`**
(part of [Stacks, Tag 06Z0]). -/
theorem exists_iso_derivedTildeEquiv_obj_of_isDQCoh :
    let _inst : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (Spec A).ringCatSheaf) :=
      standardHasDerivedCategorySpecModules A
    ∀ E : DerivedCategory (SheafOfModules.{u} (Spec A).ringCatSheaf),
      IsDQCoh (R := (Spec A).ringCatSheaf) E →
        ∃ M : DerivedCategory (ModuleCat.{u} A),
          Nonempty ((derivedQCohι A).obj ((derivedTildeEquiv A).functor.obj M) ≅ E) := by
  intro _inst E hE
  obtain ⟨F, ⟨e⟩⟩ := essImage_derivedQCohι_of_isDQCoh A E hE
  exact ⟨(derivedTildeEquiv A).inverse.obj F,
    ⟨(derivedQCohι A).mapIso ((derivedTildeEquiv A).counitIso.app F) ≪≫ e⟩⟩

end Affine

end DCAG.DerivedQCoh

end
