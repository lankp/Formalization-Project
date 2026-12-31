/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineDerivedSectionsFinrank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Quot.TwistedEulerCharacteristic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Quot.TwistedEulerFlatBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Sites.GlobalSections.ModuleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseHigherDirectImageAcyclic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyOverBaseFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeBLinear
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatBaseChangePushforwardCollapse
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModuleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesTensorQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import Preliminaries.CohomologyOnSites.FilteredColimits.CohomologyOverAnObject
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsTerminalObject
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.SingleObject
public import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveLocalization
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections

/-!
# Dimensions of global sections over the spectrum of a field

Let `U` be the spectrum of a field `k` and `P` a quasi-coherent module on the algebraic space `U`.
The global sections of `P` on the small étale site have the same dimension as the `k`-vector space
that corresponds to `P`.

## Main results

* `AlgebraicGeometry.Space.globalSectionsUnitLinearEquiv`: the global sections of the structure
  sheaf are the ring of global functions.
* `AlgebraicGeometry.Space.finrank_globalSections_free`: the global sections of a free module of
  rank `d` have rank `d`.
* `AlgebraicGeometry.Space.finrank_globalSections_eq_finrank_representedAffineSections`: the
  equality of dimensions.

## References

* [Stacks Project, Tag 0A1Q](https://stacks.math.columbia.edu/tag/0A1Q)
* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
* [Stacks Project, Tag 08EX](https://stacks.math.columbia.edu/tag/08EX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Unit

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} (O : Sheaf J RingCat.{u})

/-- The global sections of the structure sheaf are the ring of global functions, as a module over
it. -/
def globalSectionsUnitLinearEquiv :
    (DCAG.Cohomology.SiteModules.globalSectionsFunctor O).obj
      (SheafOfModules.unit O) ≃ₗ[RingCat.sectionsSubring O.obj] RingCat.sectionsSubring O.obj where
  toFun s := ⟨s.1, fun f => s.2 f⟩
  invFun r := ⟨r.1, fun f => r.2 f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Unit

/-- Let `Y` be an algebraic space with nonzero ring of global functions. The global sections of the
free `𝒪_Y`-module of rank `d` have rank `d`. -/
theorem finrank_globalSections_free (Y : AlgebraicSpaces B S hS)
    [Nontrivial (RingCat.sectionsSubring
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj)]
    (d : ℕ) :
    Module.finrank (RingCat.sectionsSubring
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj)
      ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj
        (SheafOfModules.free (ULift.{u} (Fin d)))) = d := by
  let O := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O
  let G := DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u} O
  let M := G.obj (SheafOfModules.unit O)
  let eU := globalSectionsUnitLinearEquiv O
  have : Module.Free (RingCat.sectionsSubring O.obj) M := Module.Free.of_equiv eU.symm
  have : Module.Finite (RingCat.sectionsSubring O.obj) M := Module.Finite.equiv eU.symm
  have : G.Additive := DCAG.Cohomology.SiteModules.globalSectionsFunctor_additive O
  let e₀ : SheafOfModules.free (ULift.{u} (Fin d)) ≅ ∐ fun _ : Fin d => SheafOfModules.unit O :=
    (SheafOfModules.isColimitFreeCofan (R := O) (ULift.{u} (Fin d))).coconePointUniqueUpToIso
        (coproductIsCoproduct _) ≪≫
      Sigma.whiskerEquiv (f := fun _ : ULift.{u} (Fin d) => SheafOfModules.unit O)
        (g := fun _ : Fin d => SheafOfModules.unit O) Equiv.ulift (fun _ => Iso.refl _)
  let e : G.obj (SheafOfModules.free (ULift.{u} (Fin d))) ≅ ModuleCat.of _ (Fin d → M) :=
    G.mapIso (e₀ ≪≫ (biproduct.isoCoproduct (fun _ : Fin d => SheafOfModules.unit O)).symm) ≪≫
      G.mapBiproduct _ ≪≫ ModuleCat.biproductIsoPi _
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, eU.finrank_eq, Module.finrank_self]
  simp

/-- Let `U` be the spectrum of a field `k` and `P` a quasi-coherent module on the algebraic space
`U` that corresponds to a finite-dimensional vector space. The global sections of `P` have the
dimension of this vector space. -/
theorem finrank_globalSections_eq_finrank_representedAffineSections
    (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (hU : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (P : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hP : P.IsQuasicoherentOnSite)
    (hfin : Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      ((representedAffineSections B S hS U).obj P)) :
    Module.finrank (RingCat.sectionsSubring
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
          (isAlgebraicSpace_yoneda B S hS U)).O).obj)
      ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
          (isAlgebraicSpace_yoneda B S hS U)).O)).obj P) =
      Module.finrank Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        ((representedAffineSections B S hS U).obj P) := by
  let : Field Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) := hU.toField
  let R := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  let W := (representedAffineSections B S hS U).obj P
  let d := Module.finrank R W
  let b := Module.finBasis R W
  let eL : W ≃ₗ[R] DirectSum (ULift.{u} (Fin d)) fun _ => R :=
    b.equivFun ≪≫ₗ LinearEquiv.funCongrLeft R R Equiv.ulift ≪≫ₗ
      (DirectSum.linearEquivFunOnFintype R (ULift.{u} (Fin d)) fun _ => R).symm
  let eW : W ≅ ∐ fun _ : ULift.{u} (Fin d) => ModuleCat.of R R :=
    eL.toModuleIso ≪≫
      (ModuleCat.coprodIsoDirectSum fun _ : ULift.{u} (Fin d) => ModuleCat.of R R).symm
  have := isIso_representedAffineAssociatedAdjunction_counit_app B S hS P hP
  let eP : P ≅ SheafOfModules.free (ULift.{u} (Fin d)) :=
    (asIso ((representedAffineAssociatedAdjunction B S hS U).counit.app P)).symm ≪≫
      (representedAffineAssociated B S hS U).mapIso eW ≪≫
      representedAffineAssociatedSigmaUnitIso (B := B) (S := S) (hS := hS) (U := U) d
  have : Nontrivial Γ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS (schemeSpace U).1).obj (schemeSpaceSelfChart U)), ⊤) :=
    show Nontrivial R from inferInstance
  have hnt : Nontrivial (RingCat.sectionsSubring
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O).obj) :=
    (globalSectionsChartRingEquiv B S hS (schemeSpace U)
      (isTerminalOfIsIsoChart B S hS _ (schemeSpaceSelfChart U))).toEquiv.nontrivial
  exact ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
      _).mapIso eP).toLinearEquiv.finrank_eq.trans
    (@finrank_globalSections_free B S hS (schemeSpace U) hnt d)

end AlgebraicGeometry.Space
