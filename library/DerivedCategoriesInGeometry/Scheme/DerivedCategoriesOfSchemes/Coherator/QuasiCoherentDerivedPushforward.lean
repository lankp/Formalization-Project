/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/Coherator/QuasiCoherentDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.DirectSums
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Quasi-coherence of the derived direct image

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes. If `E` has
quasi-coherent cohomology, then so has `Rf_* E` [Stacks, Tag 08D5], part (1). The derived direct
image commutes with restriction to opens of `S`, so it suffices to treat an affine scheme `S`.

## Main definitions

* `AlgebraicGeometry.derivedPushforwardRestrictOpenIso`: the derived direct image commutes with
  restriction to an open of the target.

## Main results

* `AlgebraicGeometry.isQuasicoherent_derivedPushforward`: `Rf_*` preserves quasi-coherent
  cohomology.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.ClosedSupportPerfect (pullbackOpenRestrictionIso
  derivedRestrictionAlongOpen_isRightDerived)
open DCAG.Cohomology.HigherDirectImage (moduleRestriction)
open DCAG.PseudoCoherence (mapDerivedCategoryCompHomologyFunctorIso)

-- The standard model takes precedence over the locally small one.
attribute [local instance 2000] HasDerivedCategory.standard

namespace AlgebraicGeometry

universe u

/-- The pullback of modules to an open subscheme preserves finite limits. -/
private instance preservesFiniteLimits_modulePullback_ι {X : Scheme.{u}} (W : X.Opens) :
    PreservesFiniteLimits (modulePullback W.ι.toLRSHom.toShHom) :=
  inferInstanceAs (PreservesFiniteLimits
    (modulePullback (X.toRingedSpace.ofRestrict W.isOpenEmbedding)))

/-- The pullback of modules to an open subscheme preserves finite colimits. -/
private instance preservesFiniteColimits_modulePullback_ι {X : Scheme.{u}} (W : X.Opens) :
    PreservesFiniteColimits (modulePullback W.ι.toLRSHom.toShHom) :=
  inferInstanceAs (PreservesFiniteColimits
    (modulePullback (X.toRingedSpace.ofRestrict W.isOpenEmbedding)))

/-- The restriction to an open subscheme preserves quasi-coherent cohomology. -/
private lemma isQuasicoherent_homology_mapDerivedCategory_restrict {X : Scheme.{u}} (W : X.Opens)
    (E : QuasicoherentDerivedCategory X) (k : ℤ) :
    ((DerivedCategory.homologyFunctor W.toScheme.Modules k).obj
      ((modulePullback W.ι.toLRSHom.toShHom).mapDerivedCategory.obj E.obj)).IsQuasicoherent := by
  have : ((DerivedCategory.homologyFunctor X.Modules k).obj E.obj).IsQuasicoherent :=
    E.property k
  have hrest : ((Scheme.Modules.restrictFunctor W.ι).obj
      ((DerivedCategory.homologyFunctor X.Modules k).obj E.obj)).IsQuasicoherent :=
    inferInstance
  have hlocal : ((moduleRestriction X.toRingedSpace W).obj
      ((DerivedCategory.homologyFunctor X.Modules k).obj E.obj)).IsQuasicoherent := by
    rwa [← AlgebraicGeometry.Scheme.Modules.restrictFunctor_eq_moduleRestriction X W]
  exact (SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso
    ((mapDerivedCategoryCompHomologyFunctorIso (modulePullback W.ι.toLRSHom.toShHom) k).app
      E.obj).symm
    ((SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso
      ((pullbackOpenRestrictionIso X.toRingedSpace W).app _).symm hlocal)

/-- The derived direct image commutes with restriction to an open `U` of the target:
`(Rf_* E)|_U ≅ R(f|_U)_* (E|_{f⁻¹(U)})`. -/
noncomputable def derivedPushforwardRestrictOpenIso {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) :
    RingedSpace.derivedPushforward f.toLRSHom.toShHom ⋙
        (modulePullback U.ι.toLRSHom.toShHom).mapDerivedCategory ≅
      (modulePullback (f ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapDerivedCategory ⋙
        RingedSpace.derivedPushforward (f ∣_ U).toLRSHom.toShHom :=
  have hL := (isPullback_morphismRestrict f U).flip.map Scheme.forgetToLocallyRingedSpace
  have : PreservesLimit (cospan f.toLRSHom U.ι.toLRSHom) LocallyRingedSpace.forgetToSheafedSpace :=
    LocallyRingedSpace.IsOpenImmersion.forget_preservesPullback_of_right U.ι.toLRSHom f.toLRSHom
  @DCAG.Cohomology.derivedPushforwardRestrictIso _ _ _ _ f.toLRSHom.toShHom
    (f ⁻¹ᵁ U).ι.toLRSHom.toShHom U.ι.toLRSHom.toShHom (f ∣_ U).toLRSHom.toShHom _ _
    (hL.map LocallyRingedSpace.forgetToSheafedSpace) _ _ _ _
    (RingedSpace.derivedPushforward f.toLRSHom.toShHom)
    (RingedSpace.derivedPushforward (f ∣_ U).toLRSHom.toShHom)
    (modulePullback (f ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapDerivedCategory
    (modulePullback U.ι.toLRSHom.toShHom).mapDerivedCategory
    (RingedSpace.derivedPushforwardUnit f.toLRSHom.toShHom)
    (RingedSpace.derivedPushforwardUnit (f ∣_ U).toLRSHom.toShHom)
    (modulePullback (f ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapDerivedCategoryFactorsh.inv
    (modulePullback U.ι.toLRSHom.toShHom).mapDerivedCategoryFactorsh.inv
    (RingedSpace.derivedPushforward_isRightDerivedFunctor f.toLRSHom.toShHom)
    (RingedSpace.derivedPushforward_isRightDerivedFunctor (f ∣_ U).toLRSHom.toShHom)
    (derivedRestrictionAlongOpen_isRightDerived X.toRingedSpace (f ⁻¹ᵁ U))
    (derivedRestrictionAlongOpen_isRightDerived S.toRingedSpace U)

/-- Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes. If `E` has
quasi-coherent cohomology, then so has `Rf_* E`. -/
@[stacks 08D5 "part (1)", ega "III 6.2.3" "more general"]
theorem isQuasicoherent_derivedPushforward {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (E : QuasicoherentDerivedCategory X) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent S.ringCatSheaf)
      ((RingedSpace.derivedPushforward f.toLRSHom.toShHom).obj E.obj) := by
  refine fun n ↦ isQuasicoherent_of_restrict_isAffineOpen _ fun U hU ↦ ?_
  have : IsAffine U.toScheme := hU
  have : CompactSpace U.toScheme := Scheme.compactSpace_of_isAffine _
  have h : ((DerivedCategory.homologyFunctor U.toScheme.Modules n).obj
      ((modulePullback U.ι.toLRSHom.toShHom).mapDerivedCategory.obj
        ((RingedSpace.derivedPushforward f.toLRSHom.toShHom).obj E.obj))).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor U.toScheme.Modules n).mapIso
        ((derivedPushforwardRestrictOpenIso f U).app E.obj)).symm
      (isQuasicoherent_homologyFunctor_derivedPushforward (f ∣_ U) _
        (isQuasicoherent_homology_mapDerivedCategory_restrict (f ⁻¹ᵁ U) E) n)
  refine (congrArg (fun G : S.Modules ⥤ U.toScheme.Modules ↦ (G.obj _).IsQuasicoherent)
    (AlgebraicGeometry.Scheme.Modules.restrictFunctor_eq_moduleRestriction S U)).mpr ?_
  exact (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
    (((mapDerivedCategoryCompHomologyFunctorIso (modulePullback U.ι.toLRSHom.toShHom) n).app
        ((RingedSpace.derivedPushforward f.toLRSHom.toShHom).obj E.obj)).trans
      ((pullbackOpenRestrictionIso S.toRingedSpace U).app _)) h

end AlgebraicGeometry

end
