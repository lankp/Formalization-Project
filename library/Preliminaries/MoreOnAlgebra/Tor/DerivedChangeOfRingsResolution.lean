/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedChangeOfRingsResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction

/-!
# The unit of the derived adjunction of extension of scalars at an arbitrary object

The unit of the adjunction between derived extension and restriction of scalars is the degreewise
unit at a K-flat complex. Every object of `D(R)` is isomorphic to the image of such a complex, which
gives the unit at every object.

## Main results

* `CochainComplex.DerivedExtensionScalars.exists_kFlat_model`: every object has a K-flat model.
* `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_unit_app_eq_of_model`:
  the unit in terms of a K-flat model.

## References

* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace CategoryTheory.Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- The unit at `Z` is the unit at an isomorphic object `Z'`, conjugated by the isomorphism. -/
theorem unit_app_eq_of_iso {Z Z' : C} (φ : Z ≅ Z') :
    adj.unit.app Z = φ.hom ≫ adj.unit.app Z' ≫ R.map (L.map φ.inv) := by
  simp

end CategoryTheory.Adjunction

namespace CochainComplex.DerivedExtensionScalars

universe uR uA uM wR wA

set_option linter.checkUnivs false in
/-- Every object of `D(R)` is isomorphic to the image of a K-flat complex. -/
theorem exists_kFlat_model {R : Type uR} [CommRing R]
    [HasDerivedCategory.{wR} (ModuleCat.{max uR uA uM} R)]
    (Z : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    ∃ X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ,
      CochainComplex.KFlat.{uR, max uM uA} X ∧ Nonempty (Z ≅ DerivedCategory.Q.obj X) := by
  obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := DerivedCategory.Q (C := ModuleCat.{max uR uA uM} R)) Z
  obtain ⟨X, q, hX, -, hq, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{uR, max uM uA} M
  have := hq
  exact ⟨X, hX, ⟨e.symm ≪≫ (asIso (DerivedCategory.Q.map q)).symm⟩⟩

/-- Let `φ` be an isomorphism from `Z` to the image of a K-flat complex `X`. The unit of the derived
adjunction at `Z` is the degreewise unit at `X`, followed by the inverse of the comparison and
conjugated by `φ`. -/
theorem derivedExtensionScalarsAdjunction_unit_app_eq_of_model
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    [HasDerivedCategory.{wR} (ModuleCat.{max uR uA uM} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max uR uA uM} A)] :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).Additive :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).left_adjoint_additive
    ∀ (F : CategoryTheory.Functor (DerivedCategory (ModuleCat.{max uR uA uM} R))
      (DerivedCategory (ModuleCat.{max uR uA uM} A)))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]
    (Z : DerivedCategory (ModuleCat.{max uR uA uM} R))
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hX : CochainComplex.KFlat.{uR, max uM uA} X)
    (φ : Z ≅ DerivedCategory.Q.obj X),
    letI : IsIso (comparison.app X) :=
      isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison X hX
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app Z =
      φ.hom ≫
        (DerivedCategory.Q.map
            (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
              (ComplexShape.up ℤ)).unit.app X) ≫
          (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
              (((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj X) ≫
            (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
              (inv (comparison.app X))) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory.map
          (F.map φ.inv) := by
  let _ : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).left_adjoint_additive
  intro F comparison hF Z X hX φ
  have : IsIso (comparison.app X) :=
    isIso_comparison_app_of_kFlat.{uR, uA, uM} f F comparison X hX
  rw [(derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit_app_eq_of_iso φ,
    derivedExtensionScalarsAdjunction_unit_app_eq.{uR, uA, uM} f F comparison X]

end CochainComplex.DerivedExtensionScalars
