/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentChartSchemeNonAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartIdealSheafDataComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet

/-!
# Coherent modules on a locally Noetherian chart

The restriction of a coherent `𝒪_X`-module to an étale chart with locally Noetherian scheme is
coherent.  The chart need not be affine.  This is applied to the product `W ⨯ W` of an affine chart
with itself, in the proof of Stacks 07UM.

## Main results

* `AlgebraicGeometry.Space.isFiniteType_chartSchemeModule_of_isCoherent`: the restriction of a
  coherent module to an étale chart is of finite type.
* `AlgebraicGeometry.Space.isCoherent_chartSchemeModule_of_isLocallyNoetherian`: it is coherent if
  the scheme of the chart is locally Noetherian.
* `AlgebraicGeometry.Space.isLocallyNoetherian_chartScheme`: every étale chart of a locally
  Noetherian algebraic space has a locally Noetherian scheme.

The last theorem gives a surjective affine chart `W` for which this applies to `W` and `W ⨯ W`.

## References

* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 03E8](https://stacks.math.columbia.edu/tag/03E8)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
* [Stacks Project, Tag 03EA](https://stacks.math.columbia.edu/tag/03EA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))

/-! ### The sections over an affine open of the chart scheme -/

/-- The sections of the restriction of `M` to the small étale site of a chart `V` over an object `P`
are finite if those of `M` over the chart `P` of `X` are. -/
private theorem moduleFinite_sections_chartSmallEtaleRestriction (V : SmallEtale B S hS X.1)
    (P : SmallEtale B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)))
    (h : Module.Finite
      ((structureRingSheaf B S hS X).obj.obj
        (op ((SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor.obj P).left))
      (M.val.obj
        (op ((SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor.obj P).left))) :
    Module.Finite ((chartStructureRingSheaf B S hS X V).obj.obj (op P))
      ((chartSmallEtaleRestriction B S hS X M V).val.obj (op P)) :=
  @DCAG.SheafOfModules.moduleFinite_sections_pushforward
    (SmallEtale B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V))) inferInstance
    (Over V) inferInstance
    (SmallEtale.topology B S hS (chartSpace B S hS X V).1)
    ((SmallEtale.topology B S hS X.1).over V)
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor
    (chartStructureRingSheaf B S hS X V) ((structureRingSheaf B S hS X).over V)
    (isContinuous_chartLocalization_chartSpace B S hS X V)
    (𝟙 (chartStructureRingSheaf B S hS X V)) (M.over V) P (fun x ↦ ⟨x, rfl⟩)
    (DCAG.SheafOfModules.moduleFinite_sections_pushforward
      (𝟙 ((structureRingSheaf B S hS X).over V)) M
      ((SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor.obj P)
      (fun x ↦ ⟨x, rfl⟩) h)

/-- Let `M` be a coherent `𝒪_X`-module and let `W` be an affine open of the scheme of an étale
chart. The sections over `W` of the restriction of `M` to this scheme are a finite module over the
functions on `W`. -/
theorem moduleFinite_sections_chartSchemeModule
    (hM : IsCoherent B S hS X.1 X.2 M) (V : SmallEtale B S hS X.1)
    {W : (chartScheme V).Opens} (hW : IsAffineOpen W) :
    Module.Finite ((chartScheme V).ringCatSheaf.obj.obj (op W))
      ((chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite V).val.obj (op W)) := by
  set O := _root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
    (chartScheme V) (chartFppfObject B S hS X V).left.property W
  have h := moduleFinite_sections_chartSmallEtaleRestriction B S hS X M V
    ((representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X V)).inverse.obj O)
    (moduleFinite_sections_of_isCoherent B S hS X.1 X.2 M hM
      (isAffine_chartScheme_openChartOfComparison B S hS X V hW))
  have h' := DCAG.SheafOfModules.moduleFinite_sections_pushforward
    (DCAG.SheafOfModules.reindexBackSharp
      (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X V)))
      (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X V))
      (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X V)))
    (chartSmallEtaleRestriction B S hS X M V) O
    (DCAG.SheafOfModules.surjective_reindexBackSharp_app _ _ _) h
  exact DCAG.SheafOfModules.moduleFinite_sections_of_iso
    (chartSchemeModuleIsoRestrictModule B S hS X M hM.toIsQuasicoherentOnSite V) W
    (DCAG.SheafOfModules.moduleFinite_sections_pushforward
      (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B) (chartScheme V)
        (chartFppfObject B S hS X V).left.property)
      (chartSchemeEtaleModule B S hS X M hM.toIsQuasicoherentOnSite V) W
      (_root_.AlgebraicGeometry.SmallEtale.surjective_structureMap_hom_app _ _ _ _) h')

/-! ### Finite type on an arbitrary chart -/

/-- The restriction of a coherent `𝒪_X`-module to the scheme of an étale chart is of finite type. -/
theorem isFiniteType_chartSchemeModule_of_isCoherent
    (hM : IsCoherent B S hS X.1 X.2 M) (V : SmallEtale B S hS X.1) :
    SheafOfModules.IsFiniteType (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite V) :=
  have : SheafOfModules.IsQuasicoherent
      (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite V) :=
    isQuasicoherent_chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite V
  DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_cover_isFiniteTildeOn _
    (fun W : (chartScheme V).affineOpens ↦ (W : (chartScheme V).Opens))
    (TopologicalSpace.IsOpenCover.mk
      (_root_.AlgebraicGeometry.iSup_affineOpens_eq_top (chartScheme V)))
    (fun W ↦ W.2)
    (fun W ↦ isFiniteTildeOn_of_moduleFinite_sections _ W
      (moduleFinite_sections_chartSchemeModule B S hS X M hM V W.2))

/-! ### Coherence on a chart whose scheme is locally Noetherian -/

/-- The restriction of a coherent `𝒪_X`-module to an étale chart whose scheme is locally Noetherian
is coherent. -/
theorem isCoherent_chartSchemeModule_of_isLocallyNoetherian
    (hM : IsCoherent B S hS X.1 X.2 M) (V : SmallEtale B S hS X.1)
    (hV : IsLocallyNoetherian (chartScheme V)) :
    SheafOfModules.IsCoherent (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite V) :=
  have : IsLocallyNoetherian (chartScheme V) := hV
  have : SheafOfModules.IsQuasicoherent
      (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite V) :=
    isQuasicoherent_chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite V
  have : SheafOfModules.IsFiniteType
      (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite V) :=
    isFiniteType_chartSchemeModule_of_isCoherent B S hS X M hM V
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

/-! ### Noetherian schemes among the charts -/

/-- Every étale chart of a locally Noetherian algebraic space has a locally Noetherian scheme. This
is Stacks 03E8. -/
theorem isLocallyNoetherian_chartScheme
    (hLN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (V : SmallEtale B S hS X.1) : IsLocallyNoetherian (chartScheme V) :=
  (exists_atlas_iff_forall_etale B S hS X.1
    (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) X.2).1 hLN V.obj.left V.obj.hom V.property

/-- The scheme of a Noetherian affine chart is Noetherian. -/
theorem isNoetherian_chartScheme_of_isNoetherianAffineChart (A : SmallEtale B S hS X.1)
    (hA : IsNoetherianAffineChart B S hS X.1 A) :
    _root_.AlgebraicGeometry.IsNoetherian (chartScheme A) :=
  have : IsAffine (chartScheme A) := hA.1
  have : IsLocallyNoetherian (chartScheme A) :=
    isLocallyNoetherian_of_affine_cover
      (S := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top (chartScheme A)⟩) (by simp) (fun _ ↦ hA.2)
  ⟨⟩

/-- On a quasi-separated and locally Noetherian algebraic space, the product of two charts with
quasi-compact schemes has a Noetherian scheme. -/
theorem isNoetherian_chartScheme_prod
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hLN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (U V : SmallEtale B S hS X.1)
    (hU : CompactSpace (chartScheme U)) (hV : CompactSpace (chartScheme V)) :
    _root_.AlgebraicGeometry.IsNoetherian (chartScheme (U ⨯ V)) :=
  have : IsLocallyNoetherian (chartScheme (U ⨯ V)) :=
    isLocallyNoetherian_chartScheme B S hS X hLN (U ⨯ V)
  have : CompactSpace (chartScheme (U ⨯ V)) :=
    SmallEtale.compactSpace_prod B S hS X.1 hqs U V hU hV
  ⟨⟩

/-! ### The kernel pair of a surjective Noetherian affine chart -/

/-- Let `M` be a coherent module on a Noetherian algebraic space `X`. There is a surjective étale
chart `W` of `X` whose scheme is affine and Noetherian, such that the scheme of `W ⨯ W` is
Noetherian and the restrictions of `M` to `W` and to `W ⨯ W` are coherent. -/
theorem exists_surjective_isNoetherianAffineChart_isNoetherian_prod_isCoherent_chartSchemeModule
    (hN : IsNoetherian B S hS X.1)
    (hM : IsCoherent B S hS X.1 X.2 M) :
    ∃ W : SmallEtale B S hS X.1, IsNoetherianAffineChart B S hS X.1 W ∧
      Function.Surjective (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ∧
        SheafOfModules.IsCoherent
            (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite W) ∧
          _root_.AlgebraicGeometry.IsNoetherian (chartScheme (W ⨯ W)) ∧
            SheafOfModules.IsCoherent
              (chartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite (W ⨯ W)) := by
  obtain ⟨W, hW, -, hsurj⟩ := exists_surjective_isNoetherianAffineChart B S hS X hN
  have : IsAffine (chartScheme W) := hW.1
  have hprod : _root_.AlgebraicGeometry.IsNoetherian (chartScheme (W ⨯ W)) :=
    isNoetherian_chartScheme_prod B S hS X hN.2.1 hN.2.2 W W inferInstance inferInstance
  exact ⟨W, hW, hsurj,
    isCoherent_chartSchemeModule_of_isLocallyNoetherian B S hS X M hM W
      (isLocallyNoetherian_chartScheme B S hS X hN.2.2 W),
    hprod,
    isCoherent_chartSchemeModule_of_isLocallyNoetherian B S hS X M hM (W ⨯ W)
      hprod.toIsLocallyNoetherian⟩

end AlgebraicGeometry.Space
