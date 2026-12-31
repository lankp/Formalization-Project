/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectionFormulaOpenImmersionBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaOverSpec
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism

/-!
# The projection formula for complexes with quasi-coherent cohomology

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes.  For `E` in
`D_QCoh(𝒪_X)` and `K` in `D_QCoh(𝒪_Y)`, the map `Rf_* E ⊗ K ⟶ Rf_*(E ⊗ Lf^* K)` is an isomorphism.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_isAffine`: the case of an
  affine `Y`.
* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_quasiCoherent`: the
  statement, [Stacks, Tag 08EU].

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ExtensionByZeroModules
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Cohomology.DerivedProjectionFormula

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Isomorphisms of schemes -/

/-- The isomorphism of ringed spaces given by an isomorphism of schemes. -/
def ringedSpaceIsoOfSchemeIso {X Y : Scheme.{u}} (s : X ≅ Y) :
    X.toRingedSpace ≅ Y.toRingedSpace :=
  (Scheme.forgetToLocallyRingedSpace ⋙
    AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace).mapIso s

/-- The derived pullback along an isomorphism of schemes reflects isomorphisms. -/
theorem isIso_of_isIso_derivedPullback_map_of_schemeIso {X Y : Scheme.{u}} (s : X ≅ Y)
    {A B : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))}
    (φ : A ⟶ B)
    (h : IsIso ((derivedPullback s.hom.toLRSHom.toShHom).map φ)) : IsIso φ := by
  have : (derivedPullback (ringedSpaceIsoOfSchemeIso s).hom).IsEquivalence :=
    (DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackEquivalence
      (ringedSpaceIsoOfSchemeIso s)).isEquivalence_functor
  have : IsIso ((derivedPullback (ringedSpaceIsoOfSchemeIso s).hom).map φ) := h
  exact isIso_of_reflects_iso φ (derivedPullback (ringedSpaceIsoOfSchemeIso s).hom)

/-! ### Affine bases -/

section Affine

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y] [QuasiCompact f] [QuasiSeparated f]
  (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
  (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
    (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E).IsQuasicoherent)

include hE in
/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated with `Y` affine.  For `E` in `D_QCoh(𝒪_X)`
and `K` in `D_QCoh(𝒪_Y)`, the map `Rf_* E ⊗ K ⟶ Rf_*(E ⊗ Lf^* K)` is an isomorphism. -/
theorem isIso_projectionFormulaMap_of_isAffine
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) j).obj K).IsQuasicoherent) :
    IsIso (projectionFormulaMap f.toLRSHom.toShHom E K) := by
  have sq : IsPullback (𝟙 X) (f ≫ Y.isoSpec.hom) f Y.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  refine isIso_of_isIso_derivedPullback_map_of_schemeIso Y.isoSpec.symm _ ?_
  exact isIso_derivedPullback_map_projectionFormulaMap_of_isOpenImmersion (𝟙 X)
    (f ≫ Y.isoSpec.hom) f Y.isoSpec.inv sq E K
    (isIso_projectionFormulaMap_of_spec (Γ(Y, ⊤)) (f ≫ Y.isoSpec.hom)
      ((derivedPullback (𝟙 X : X ⟶ X).toLRSHom.toShHom).obj E)
      (fun j ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel
        (𝟙 X : X ⟶ X) E hE j)
      ((derivedPullback Y.isoSpec.inv.toLRSHom.toShHom).obj K)
      (fun j ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel
        Y.isoSpec.inv K hK j))

end Affine

/-! ### The general case -/

section Main

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
  (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
    (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj E).IsQuasicoherent)

include hE

/-- The restriction of the map `Rf_* E ⊗ K ⟶ Rf_*(E ⊗ Lf^* K)` to an affine open of `Y` is an
isomorphism, for `E` and `K` with quasi-coherent cohomology. -/
theorem isIso_jStar_mapDerivedCategory_map_projectionFormulaMap_of_isAffineOpen
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) j).obj K).IsQuasicoherent)
    (U : Y.affineOpens) :
    IsIso ((jStar (U : Y.Opens) (structureSheafRing Y.toRingedSpace)).mapDerivedCategory.map
      (projectionFormulaMap f.toLRSHom.toShHom E K)) := by
  have : IsAffine (U : Y.Opens).toScheme := U.2
  have sq : IsPullback (f ⁻¹ᵁ (U : Y.Opens)).ι (f ∣_ (U : Y.Opens)) f (U : Y.Opens).ι :=
    (isPullback_morphismRestrict f (U : Y.Opens)).flip
  have hstep := isIso_derivedPullback_map_projectionFormulaMap_of_isOpenImmersion
    (f ⁻¹ᵁ (U : Y.Opens)).ι (f ∣_ (U : Y.Opens)) f (U : Y.Opens).ι sq E K
    (isIso_projectionFormulaMap_of_isAffine (f ∣_ (U : Y.Opens))
      ((derivedPullback (f ⁻¹ᵁ (U : Y.Opens)).ι.toLRSHom.toShHom).obj E)
      (fun j ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel
        (f ⁻¹ᵁ (U : Y.Opens)).ι E hE j)
      ((derivedPullback (U : Y.Opens).ι.toLRSHom.toShHom).obj K)
      (fun j ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel
        (U : Y.Opens).ι K hK j))
  exact (NatIso.isIso_map_iff
    (DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenRestrictionIso
      Y.toRingedSpace (U : Y.Opens))
    (projectionFormulaMap f.toLRSHom.toShHom E K)).1 hstep

/-- **Stacks Project, Tag 08EU.** Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism
of schemes.  For `E` in `D_QCoh(𝒪_X)` and `K` in `D_QCoh(𝒪_Y)`, the map `Rf_* E ⊗ K ⟶ Rf_*(E ⊗ Lf^*
K)` is an isomorphism. -/
@[stacks 08EU]
theorem isIso_projectionFormulaMap_quasiCoherent
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) j).obj K).IsQuasicoherent) :
    IsIso (projectionFormulaMap f.toLRSHom.toShHom E K) :=
  DCAG.Cohomology.isIso_of_isIso_jStar_mapDerivedCategory_map
    (structureSheafRing Y.toRingedSpace) (fun U : Y.affineOpens ↦ (U : Y.Opens))
    (iSup_affineOpens_eq_top Y) (projectionFormulaMap f.toLRSHom.toShHom E K)
    (isIso_jStar_mapDerivedCategory_map_projectionFormulaMap_of_isAffineOpen f E hE K hK)

end Main

end DCAG.Cohomology.DerivedProjectionFormula

end
