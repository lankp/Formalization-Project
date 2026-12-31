/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/DerivedPullbackMonoidalModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Functor.TransportBifunctorComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackMonoidalKFlat
public import Preliminaries.CohomologyOnSites.DerivedTensor.ModelComparisonKFlat
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonPullbackKFlat

/-!
# The comparison of derived pullback and tensor product for two models of the derived category

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The derived categories have a standard
model and a locally small one. The comparison `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L` for the locally
small model corresponds to the one for the standard model.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal_δ_model`: the comparisons
  for the two models correspond.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open CochainComplex.KFlatBifunctor RingedSpaceModuleAdjunction
open scoped CategoryTheory.Prod

universe w₁ w₂ u

namespace DCAG.Cohomology.DerivedPullbackTensor

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules
  monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory
  abelianStructureSheafRing hasDerivedCategoryModulesX hasDerivedCategoryModulesY

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Let `K` be a K-flat complex. The comparison `Lf^* K ⟶ f^* K` for the locally small model
corresponds to the one for the standard model. -/
private lemma derivedPullbackModelIso_hom_app_comp_derivedFunctorQComparison
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : KFlat (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) K) :
    letI := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing X))
    letI := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing Y))
    (DCAG.DerivedModel.derivedPullbackModelIso f).hom.app
        ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj K) ≫
      CochainComplex.KFlatMonoidal.derivedFunctorQComparison
        (DCAG.KFlat.modulePullback f) (kFlat_pullbackComplex f)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
        (derivedPullbackKFlatIso f) hK =
    (DCAG.Injectives.grothendieckModelEquiv
        (SheafOfModules.{u} (structureSheafRing X))).functor.map
      ((derivedPullbackNatTrans f).app K) :=
  DCAG.DerivedModel.derivedPullbackModelIso_hom_app_Q_comp f K

/-- Let `K` be a K-flat complex. The comparison `Lf^* K ⟶ f^* K` for the locally small model is the
image of the one for the standard model, after the isomorphism of the two derived pullbacks. -/
private lemma derivedPullbackModelIso_inv_app_comp_map
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : KFlat (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) K) :
    letI := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing X))
    letI := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing Y))
    (DCAG.DerivedModel.derivedPullbackModelIso f).inv.app
        ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj K) ≫
      (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing X))).functor.map
        ((derivedPullbackNatTrans f).app K) =
      CochainComplex.KFlatMonoidal.derivedFunctorQComparison
        (DCAG.KFlat.modulePullback f) (kFlat_pullbackComplex f)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
        (derivedPullbackKFlatIso f) hK :=
  (Iso.inv_comp_eq ((DCAG.DerivedModel.derivedPullbackModelIso f).app _)).2
    (derivedPullbackModelIso_hom_app_comp_derivedFunctorQComparison f K hK).symm

/-- For K-flat complexes `K` and `L`, the morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* K ⊗ f^* L` is a
monomorphism. -/
private lemma mono_derivedFunctorQComparison_tensor
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : KFlat (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) K)
    (hL : KFlat (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) L) :
    Mono (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).map
          (CochainComplex.KFlatMonoidal.derivedFunctorQComparison
            (DCAG.KFlat.modulePullback f) (kFlat_pullbackComplex f)
            (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
            (derivedPullbackKFlatIso f) hK)).app _ ≫
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj _).map
          (CochainComplex.KFlatMonoidal.derivedFunctorQComparison
            (DCAG.KFlat.modulePullback f) (kFlat_pullbackComplex f)
            (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
            (derivedPullbackKFlatIso f) hL) ≫
      ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf).comparison
          ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
          (kFlat_pullbackComplex f K hK) (kFlat_pullbackComplex f L hL)).hom) := by
  have iso := fun {M} (hM : KFlat _ M) ↦
    CochainComplex.KFlatMonoidal.isIso_derivedFunctorQComparison
      (DCAG.KFlat.modulePullback f) (kFlat_pullbackComplex f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
      (derivedPullbackKFlatIso f) hM
  exact @IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom
    (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).mapIso
        (@asIso _ _ _ _ _ (iso hK))).app _ ≪≫
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj _).mapIso
        (@asIso _ _ _ _ _ (iso hL)) ≪≫
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf).comparison
        ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
        (kFlat_pullbackComplex f K hK) (kFlat_pullbackComplex f L hL)))

open DCAG.DerivedTensor.RingedSite DCAG.Injectives
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces in
/-- The statement of `derivedPullbackCanonicalMonoidal_δ_model` for a pair of K-flat complexes. -/
private lemma derivedPullbackCanonicalMonoidal_δ_model_kFlat
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : KFlat (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) K)
    (hL : KFlat (curriedTensor (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) L) :
    letI := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing X))
    letI := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing Y))
    @Functor.OplaxMonoidal.δ _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
        (derivedPullbackCanonicalMonoidal f).toOplaxMonoidal
        ((@DerivedCategory.Q _ _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
            (SheafOfModules.{u} (structureSheafRing Y)))).obj K)
        ((@DerivedCategory.Q _ _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
            (SheafOfModules.{u} (structureSheafRing Y)))).obj L) =
      Functor.transportBifunctorComparison
        (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing Y))).functor
        (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing X))).functor
        (DCAG.DerivedModel.derivedPullbackModelIso f)
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso Y.sheaf)
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso X.sheaf)
        (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f)
        ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj K)
        ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj L) := by
  let := hasDerivedCategoryOfIsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing X))
  let := hasDerivedCategoryOfIsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing Y))
  have hls := derivedPullbackCanonicalMonoidal_δ_comp f K L hK hL
  have hst := @derivedPullbackCanonicalMonoidal_δ_comp _ _ f (HasDerivedCategory.standard _)
    (HasDerivedCategory.standard _) K L hK hL
  have hB2 := derivedPullbackCanonicalMonoidal_δ_eq_derivedPullbackTensorIso f
    ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj K)
    ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj L)
  have f₃ := Functor.map_comp_eq_of_eq
    (grothendieckModelEquiv (SheafOfModules.{u} (structureSheafRing X))).functor
    ((congrArg (· ≫ _) hB2).symm.trans hst)
  have f₁ := (Functor.bifunctor_map_comp_map (derivedTensorProductFunctor X.sheaf) _ _ _ _).trans
    (congrArg₂ (fun a b ↦ ((derivedTensorProductFunctor X.sheaf).map a).app _ ≫
      ((derivedTensorProductFunctor X.sheaf).obj _).map b)
      (derivedPullbackModelIso_hom_app_comp_derivedFunctorQComparison f K hK)
      (derivedPullbackModelIso_hom_app_comp_derivedFunctorQComparison f L hL))
  have f₂ := (Functor.whiskering_iso_inv_naturality_assoc _
    (derivedTensorProductFunctorModelIso X.sheaf) ((derivedPullbackNatTrans f).app K)
      ((derivedPullbackNatTrans f).app L) _).symm.trans (congrArg (_ ≫ ·)
    (derivedTensorProductFunctorModelIso_inv_app_app_comp_comparison_hom
      X.sheaf _ _ (kFlat_pullbackComplex f K hK) (kFlat_pullbackComplex f L hL)))
  have f₄ := ((DCAG.DerivedModel.derivedPullbackModelIso f).inv.naturality
    ((@DerivedTensorProduct.comparison _ _ _ Y.sheaf _ _ (HasDerivedCategory.standard _) _ _ _
      (@canonicalDerivedTensorProduct _ _ _ Y.sheaf _ _ (HasDerivedCategory.standard _) _ _ _)
        K L hK hL).hom)).symm
  have f₆ := ((derivedPullback f).map_comp _ _).symm.trans (congrArg (derivedPullback f).map
    (derivedTensorProductFunctorModelIso_hom_app_app_comp_map_comparison_hom Y.sheaf K L hK hL))
  exact Functor.eq_comp_of_squares (mono_derivedFunctorQComparison_tensor f K L hK hL) hls
    f₁ f₂ f₃ f₄ (derivedPullbackModelIso_inv_app_comp_map f _
      (CochainComplex.KFlatMonoidal.kFlat_tensor _ hK hL)) f₆

open DCAG.Injectives in
open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules) in
/-- Let `G` be the equivalence from the standard to the locally small model of the derived category.
For `K` and `L` in the standard model of `D(O_Y)`, the comparison of `Lf^*` at `G K` and `G L` is
the image of the comparison `pullbackTensorComparison` at `K` and `L`. -/
theorem derivedPullbackCanonicalMonoidal_δ_model
    (K L : @DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) _ _
      (HasDerivedCategory.standard _)) :
    letI := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing X))
    letI := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing Y))
    @Functor.OplaxMonoidal.δ _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
        (derivedPullbackCanonicalMonoidal f).toOplaxMonoidal
        ((DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing Y))).functor.obj K)
        ((DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing Y))).functor.obj L) =
      Functor.transportBifunctorComparison
        (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing Y))).functor
        (DCAG.Injectives.grothendieckModelEquiv
          (SheafOfModules.{u} (structureSheafRing X))).functor
        (DCAG.DerivedModel.derivedPullbackModelIso f)
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso Y.sheaf)
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso X.sheaf)
        (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f) K L := by
  let := hasDerivedCategoryOfIsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing X))
  let := hasDerivedCategoryOfIsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing Y))
  refine Functor.eq_transportBifunctorComparison _ _ _ _ _ _
    (fun K L ↦ @Functor.OplaxMonoidal.δ _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
        (@DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback _ _ f
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _) inferInstance)
        (derivedPullbackCanonicalMonoidal f).toOplaxMonoidal K L)
    (fun u v ↦ (@Functor.OplaxMonoidal.δ_natural _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal Y.sheaf) _ _
        (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal X.sheaf)
        (@DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback _ _ f
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _)
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} _) inferInstance)
        (derivedPullbackCanonicalMonoidal f).toOplaxMonoidal _ _ _ _ u v).symm)
    (fun M ↦ ∃ (P : CochainComplex (Modules Y) ℤ) (_ : KFlat (curriedTensor (Modules Y)) P),
      M = (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj P) ?_ ?_ K L
  · intro M
    obtain ⟨P, π, hP, hπ⟩ := DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso Y.sheaf
      ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).objPreimage M)
    have : IsIso ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).map π) :=
      (@DerivedCategory.isIso_Q_map_iff_quasiIso _ _ _ (HasDerivedCategory.standard _) _ _ π).2 hπ
    exact ⟨_, ⟨P, hP, rfl⟩,
      ⟨asIso ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).map π) ≪≫
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).objObjPreimageIso M⟩⟩
  · rintro _ _ ⟨P, hP, rfl⟩ ⟨P', hP', rfl⟩
    exact derivedPullbackCanonicalMonoidal_δ_model_kFlat f P P' hP hP'

end DCAG.Cohomology.DerivedPullbackTensor
