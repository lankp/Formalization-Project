/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaUnitCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaInvertibility
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.SheavesOfModules.Duality.RightUnitorCoherenceInvariance
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# Derived pullback, tensor products and the right unit constraint, by K-flat complexes

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The compatibility of
`Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L` with the right unit constraints holds for all `K` in `D(O_Y)` if
it holds for K-flat complexes. The comparison and the unit constraints are given by those of
complexes.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.rightUnitorCoherence_of_kFlat`: the reduction.
* `DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison_app_q_of_kFlat`,
  `DCAG.Cohomology.DerivedProjectionFormula.derivedTensorRightUnitorNatIso_hom_app_q`: the values at
  complexes.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedProjectionFormula

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `ν : Lf^* O_Y ≅ O_X`. If `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L`, for `L = O_Y`, is compatible
with `ν` and the right unit constraints at each K-flat complex `K`, then it is so at every object
`K` of `D(O_Y)`. -/
theorem rightUnitorCoherence_of_kFlat
    (ν : (derivedPullback f).obj (singleUnit Y) ≅ singleUnit X)
    (h : ∀ K : CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ,
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K →
      (pullbackTensorComparison f).app (DerivedCategory.Q.obj K, singleUnit Y) ≫
          (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
            ((𝟙 ((derivedPullback f).obj (DerivedCategory.Q.obj K)) ×ₘ ν.hom) :
              (((derivedPullback f).obj (DerivedCategory.Q.obj K),
                  (derivedPullback f).obj (singleUnit Y)) : _ × _) ⟶
                ((derivedPullback f).obj (DerivedCategory.Q.obj K), singleUnit X)) ≫
            ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).app
              ((derivedPullback f).obj (DerivedCategory.Q.obj K))).hom =
        (derivedPullback f).map
          ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).app
            (DerivedCategory.Q.obj K)).hom)
    (Z : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    (pullbackTensorComparison f).app (Z, singleUnit Y) ≫
        (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
          ((𝟙 ((derivedPullback f).obj Z) ×ₘ ν.hom) :
            (((derivedPullback f).obj Z, (derivedPullback f).obj (singleUnit Y)) : _ × _) ⟶
              ((derivedPullback f).obj Z, singleUnit X)) ≫
          ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).app
            ((derivedPullback f).obj Z)).hom =
      (derivedPullback f).map
        ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).app Z).hom := by
  have hloc := DCAG.DerivedTensor.RingedSite.kFlatQ_isLocalization Y.sheaf
  have hes := CochainComplex.KFlatBifunctor.kFlatQ_essSurj
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
  refine DCAG.AlgebraicGeometry.ProjectionFormula.rightUnitorCoherence_of_essSurj _ _
    (pullbackTensorComparison f)
    (fun W ↦ (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).app W)
    (fun W ↦ (DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).app W) ν
    (CochainComplex.KFlatBifunctor.kFlatQ
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))
    (fun u ↦ DCAG.RingedSpace.derivedTensorRightUnitor_naturality Y u)
    (fun u ↦ DCAG.RingedSpace.derivedTensorRightUnitor_naturality X u) ?_ Z
  intro M
  exact DCAG.AlgebraicGeometry.ProjectionFormula.rightUnitorCoherence_of_iso _ _
    (pullbackTensorComparison f)
    (fun W ↦ (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).app W)
    (fun W ↦ (DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).app W) ν
    (fun u ↦ DCAG.RingedSpace.derivedTensorRightUnitor_naturality Y u)
    (fun u ↦ DCAG.RingedSpace.derivedTensorRightUnitor_naturality X u)
    ((DerivedCategory.quotientCompQhIso _).app M.obj.as) (h M.obj.as M.property)

/-! ### Values at complexes -/

section Formulas

attribute [local instance] DCAG.Cohomology.DerivedPullbackTensor.kFlatQPair_isLocalization

/-- At a pair of K-flat objects of the homotopy category, the comparison
`Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L` is given by the comparison `modelComparison` of complexes. -/
theorem derivedPullbackTensorIso_hom_app_q_models
    (M : (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ×
      (CochainComplex.KFlatBifunctor.kFlatObjects
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso f).hom.app
        (DerivedCategory.Q.obj M.1.obj.as, DerivedCategory.Q.obj M.2.obj.as) =
      (DCAG.Cohomology.DerivedPullbackTensor.modelComparison f M.1.obj.as M.2.obj.as
        M.1.property M.2.property).hom := by
  have h1 : (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso f).hom.app
      ((DCAG.Cohomology.DerivedPullbackTensor.kFlatQPair (Y := Y)).obj M) =
      (DCAG.Cohomology.DerivedPullbackTensor.modelsComparison f).hom.app M := by
    dsimp only [DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso,
      Localization.liftNatIso]
    rw [Localization.liftNatTrans_app]
    simp [Localization.Lifting.iso]
  have hpe : IsIso ((DCAG.Cohomology.DerivedPullbackTensor.pullbackOfTensor f).map
      (DCAG.Cohomology.DerivedPullbackTensor.kFlatQPairIso M).hom) :=
    ((DCAG.Cohomology.DerivedPullbackTensor.pullbackOfTensor f).mapIso
      (DCAG.Cohomology.DerivedPullbackTensor.kFlatQPairIso M)).isIso_hom
  apply (cancel_epi ((DCAG.Cohomology.DerivedPullbackTensor.pullbackOfTensor f).map
    (DCAG.Cohomology.DerivedPullbackTensor.kFlatQPairIso M).hom)).1
  rw [(DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso f).hom.naturality
    (DCAG.Cohomology.DerivedPullbackTensor.kFlatQPairIso M).hom, h1]
  dsimp only [DCAG.Cohomology.DerivedPullbackTensor.modelsComparison,
    NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.mapIso_inv]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- For K-flat complexes `K` and `L`, the comparison `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L` is the
comparison `modelComparison` of complexes. -/
theorem pullbackTensorComparison_app_q_of_kFlat
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (pullbackTensorComparison f).app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
      (DCAG.Cohomology.DerivedPullbackTensor.modelComparison f K L hK hL).hom :=
  derivedPullbackTensorIso_hom_app_q_models f
    (⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K, hK⟩,
      ⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L, hL⟩)

end Formulas

/-- For a complex `K`, the right unit constraint `K ⊗^L O_Z ⟶ K` is the isomorphism
`K ⊗^L O_Z ≅ Tot(K ⊗ O_Z)`, followed by the right unit constraint of complexes. -/
theorem derivedTensorRightUnitorNatIso_hom_app_q (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Z)) ℤ) :
    (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).hom.app (DerivedCategory.Q.obj K) =
      ((canonicalDerivedTensorProduct Z.sheaf).comparisonRight K
          (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Z))
          (DCAG.SheafOfModules.isKFlat_single_unit
            (AlgebraicGeometry.RingedSpace.toRingedSite Z).O)).hom ≫
        DerivedCategory.Q.map
          ((tensorComplexRightUnitorNatIso (AlgebraicGeometry.RingedSpace.toRingedSite Z)).app
            K).hom :=
  DerivedTensorProduct.rightUnitorNatIso_hom_app_q (AlgebraicGeometry.RingedSpace.toRingedSite Z)
    (canonicalDerivedTensorProduct Z.sheaf) K

end DCAG.Cohomology.DerivedProjectionFormula

end
