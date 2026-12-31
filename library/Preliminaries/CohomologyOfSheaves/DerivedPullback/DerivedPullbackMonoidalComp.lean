/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/DerivedPullbackMonoidalComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackKFlatMonoidal
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatMonoidalFunctorComp

/-!
# The composition isomorphism of derived pullbacks is monoidal

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. The isomorphism
`Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` is compatible with the monoidal structures of the three derived
pullbacks.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.isMonoidal_modulePullbackComp_hom`: the statement for
  sheaves of modules.
* `DCAG.Cohomology.DerivedPullbackTensor.isMonoidal_derivedPullbackCompIsoCanonical_hom`,
  `DCAG.Cohomology.DerivedPullbackTensor.isMonoidal_derivedPullbackCompIsoCanonical_hom_canonical`:
  the statement for the derived pullbacks, for the two forms of the derived tensor product.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open CochainComplex.KFlatBifunctor RingedSpaceModuleAdjunction

universe w₁ w₂ w₃ u

namespace DCAG.Cohomology.DerivedPullbackTensor

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The tensor product of two morphisms for `SheafOfModules.monoidalCategorySheafTensor` is their
tensor product for `DCAG.PullbackGradedAlgebra.monoidalCategory`: the two structures have the
same whiskerings. -/
lemma tensorHom_eq_strict
    {A A' B B' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)}
    (u : A ⟶ A') (v : B ⟶ B') :
    u ⊗ₘ v = @MonoidalCategoryStruct.tensorHom _ _
      (DCAG.PullbackGradedAlgebra.monoidalCategory X).toMonoidalCategoryStruct _ _ _ _ u v :=
  (tensorHom_def u v).trans ((congrArg₂ (· ≫ ·) (DCAG.RingedSpace.whiskerRight_eq_strict u B)
    (DCAG.RingedSpace.whiskerLeft_eq_strict A' v)).trans
      (@tensorHom_def _ _ (DCAG.PullbackGradedAlgebra.monoidalCategory X) _ _ _ _ u v).symm)

/-- The compatibility of the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` with the units. -/
private lemma modulePullbackComp_unit_aux :
    (modulePullbackObjUnitIso f).inv ≫ (modulePullback f).map (modulePullbackObjUnitIso g).inv ≫
        (DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app
          (SheafOfModules.unit (structureSheafRing Z)) =
      (modulePullbackObjUnitIso (f ≫ g)).inv := by
  have h : (DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app
        (SheafOfModules.unit (structureSheafRing Z)) ≫ (modulePullbackObjUnitIso (f ≫ g)).hom =
      (modulePullback f).map (modulePullbackObjUnitIso g).hom ≫ (modulePullbackObjUnitIso f).hom :=
    DCAG.PullbackTensorCoherence.pullbackUnitComparison_comp f g
  rw [← cancel_mono (modulePullbackObjUnitIso (f ≫ g)).hom, Iso.inv_hom_id, Category.assoc,
    Category.assoc, h, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

section Strict

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-- The tensor half of `isMonoidal_modulePullbackComp_hom`, for the monoidal structure
`DCAG.PullbackGradedAlgebra.monoidalCategory`: it is
`DCAG.PullbackTensorCoherence.pullbackTensorComparison_comp` with the comparisons inverted. -/
private lemma modulePullbackComp_tensor_aux (A B : SheafOfModules.{u}
    (DCAG.RingedSpace.structureRingSheaf Z)) :
    letI := DCAG.PullbackTensor.isIso_comparison (f ≫ g) A B
    inv (DCAG.PullbackTensorCoherence.pullbackTensorComparison f
        ((DCAG.RingedSpace.pullbackFunctor g).obj A)
        ((DCAG.RingedSpace.pullbackFunctor g).obj B)) ≫
      (DCAG.RingedSpace.pullbackFunctor f).map
        (inv (DCAG.PullbackTensorCoherence.pullbackTensorComparison g A B)) ≫
        (DCAG.PullbackTensorCoherence.pullbackCompIso f g).hom.app (A ⊗ B) =
      ((DCAG.PullbackTensorCoherence.pullbackCompIso f g).hom.app A ⊗ₘ
        (DCAG.PullbackTensorCoherence.pullbackCompIso f g).hom.app B) ≫
        inv (DCAG.PullbackTensorCoherence.pullbackTensorComparison (f ≫ g) A B) := by
  rw [IsIso.eq_comp_inv, Category.assoc, Category.assoc,
    DCAG.PullbackTensorCoherence.pullbackTensorComparison_comp, Functor.map_inv,
    IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc]

end Strict

/-- The isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` of functors on sheaves of modules is monoidal. -/
theorem isMonoidal_modulePullbackComp_hom :
    NatTrans.IsMonoidal
      (@id (DCAG.KFlat.modulePullback g ⋙ DCAG.KFlat.modulePullback f ≅
          DCAG.KFlat.modulePullback (f ≫ g))
        (DCAG.DerivedPullback.Composition.modulePullbackComp f g)).hom where
  unit := modulePullbackComp_unit_aux f g
  tensor A B := by
    rw [tensorHom_eq_strict]
    exact modulePullbackComp_tensor_aux f g A B

attribute [local instance] abelianStructureSheafRing

section Model

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (structureSheafRing Z))]

attribute [local instance] hasDerivedCategoryModulesX

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` is monoidal, for the monoidal structures
`derivedPullbackKFlatMonoidal`. -/
theorem isMonoidal_derivedPullbackCompIsoCanonical_hom :
    @NatTrans.IsMonoidal _ _ (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Z.sheaf) _ _
      (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) _ _
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom
      (@Functor.LaxMonoidal.comp _ _ (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Z.sheaf)
        _ _ (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Y.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) _ _
        (derivedPullbackKFlatMonoidal g).toLaxMonoidal
        (derivedPullbackKFlatMonoidal f).toLaxMonoidal)
      (derivedPullbackKFlatMonoidal (f ≫ g)).toLaxMonoidal := by
  have := isMonoidal_modulePullbackComp_hom f g
  have key :=
    DerivedPushforwardComposition.derivedPullbackCompIsoCanonical_hom_app_comp_comparison
      f g
  exact CochainComplex.KFlatMonoidal.isMonoidal_derivedFunctorMonoidal_comp
    (kFlat_pullbackComplex g) (kFlat_pullbackComplex f) (kFlat_pullbackComplex (f ≫ g))
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution Z.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution X.sheaf)
    _ _ _ (derivedPullbackKFlatIso g) (derivedPullbackKFlatIso f) (derivedPullbackKFlatIso (f ≫ g))
    (@id (DCAG.KFlat.modulePullback g ⋙ DCAG.KFlat.modulePullback f ≅
          DCAG.KFlat.modulePullback (f ≫ g))
        (DCAG.DerivedPullback.Composition.modulePullbackComp f g))
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom
    (fun K ↦ key K.obj)

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` is monoidal, for the monoidal structures
`derivedPullbackCanonicalMonoidal`. -/
theorem isMonoidal_derivedPullbackCompIsoCanonical_hom_canonical :
    @NatTrans.IsMonoidal _ _
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Z.sheaf) _ _
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf) _ _
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom
      (@Functor.LaxMonoidal.comp _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Z.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf) _ _
        (derivedPullbackCanonicalMonoidal g).toLaxMonoidal
        (derivedPullbackCanonicalMonoidal f).toLaxMonoidal)
      (derivedPullbackCanonicalMonoidal (f ≫ g)).toLaxMonoidal :=
  @NatTrans.IsMonoidal.reseat_comp _ _ _ _ _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Z.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) _ _ _ _ _ _ _ _ _
    (derivedPullbackKFlatMonoidal g) (derivedPullbackKFlatMonoidal f)
    (derivedPullbackKFlatMonoidal (f ≫ g))
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom
    (isMonoidal_derivedPullbackCompIsoCanonical_hom f g)
    (DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso Z.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso Z.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso Y.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso X.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf)

end Model

end DCAG.Cohomology.DerivedPullbackTensor

end
