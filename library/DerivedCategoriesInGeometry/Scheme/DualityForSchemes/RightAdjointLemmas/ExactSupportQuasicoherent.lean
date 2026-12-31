/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PseudoCoherentMorphism.FiniteMorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeSheafPseudoCoherentHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerivedInternalHomBifunctor
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Noetherian
public import SchemeTheory.MorphismsOfSchemes.ClosedPushforward.Quasicoherent
import Preliminaries.Tags.StacksAttribute

/-!
# Derived sheaf Hom with exact support on quasi-coherent complexes

Let `i : Z ⟶ X` be a pseudo-coherent closed immersion of schemes. Then `Rℋom(𝒪_Z, -)` maps
`D⁺_QCoh(𝒪_X)` to `D⁺_QCoh(𝒪_Z)`: its direct image is `Rℋom_X(i_* 𝒪_Z, -)`, and `i_* 𝒪_Z` is
pseudo-coherent.

## Main definitions

* `AlgebraicGeometry.Scheme.pushforwardDerivedStructureSheafIso`: `i_* 𝒪_Z` in the derived category
  is the module `i_* 𝒪_Z` in degree zero.

## Main results

* `AlgebraicGeometry.Scheme.isQuasicoherent_of_pushforward`: a module on `Z` with quasi-coherent
  direct image is quasi-coherent.
* `AlgebraicGeometry.Scheme.isPseudoCoherent_pushforward_derivedStructureSheaf`: `i_* 𝒪_Z` is
  pseudo-coherent.
* `AlgebraicGeometry.Scheme.derivedSheafHomExactSupport_mem_derivedCategoryBPlus`: the statement
  above.

## References

* [Stacks Project, Tag 0A78](https://stacks.math.columbia.edu/tag/0A78)
* [Stacks Project, Tag 0A77](https://stacks.math.columbia.edu/tag/0A77)
* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 0AVX](https://stacks.math.columbia.edu/tag/0AVX)
* [Stacks Project, Tag 01QY](https://stacks.math.columbia.edu/tag/01QY)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open RingedSpaceModuleAdjunction

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

/-- The functor `Rℋom(𝒪_Z, -)` maps bounded below objects to bounded below objects. -/
theorem isBoundedBelow_derivedSheafHomExactSupport_obj
    (S : ClosedQuotientMorphismOfRingedSpaces.{u})
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)))
    (hK : DerivedCategoryB.IsBoundedBelow K) :
    DerivedCategoryB.IsBoundedBelow (S.derivedSheafHomExactSupport.obj K) := by
  obtain ⟨n, hn⟩ := hK
  have hGE : K.IsGE n := (DerivedCategory.isGE_iff K n).2 hn
  have h := DCAG.DerivedFunctor.isGE_totalRightDerived_obj S.sheafHomExactSupport K n
  exact ⟨n, (DerivedCategory.isGE_iff _ n).1 h⟩

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

namespace AlgebraicGeometry

namespace Scheme

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- An `𝒪_Z`-module whose direct image along a closed immersion is quasi-coherent is quasi-coherent.
-/
theorem isQuasicoherent_of_pushforward (M : Z.Modules)
    (hM : ((modulePushforward
      (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  set S := DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i with hS
  set F := modulePushforward S.i with hF
  have hAnn := (DCAG.ClosedImmersionPushforward.ClosedQuotient.modulePushforward_essImage_iff S
    (F.obj M)).1 ⟨M, ⟨Iso.refl _⟩⟩
  have hG : (DCAG.Modules.pushforwardQcoh i).essImage ⟨F.obj M, hM⟩ :=
    (DCAG.ClosedImmersion.pushforwardQcoh_essImage_iff i (F.obj M) hM).2 hAnn
  obtain ⟨N, ⟨e⟩⟩ := hG
  have e' : F.obj N.obj ≅ F.obj M :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapIso e
  exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso
    (F.preimageIso e') N.property

/-- If `K` is bounded below and `i_* Rℋom(𝒪_Z, K)` has quasi-coherent cohomology, then
`Rℋom(𝒪_Z, K)` is in `D⁺_QCoh(𝒪_Z)`. -/
private theorem derivedCategoryBPlus_derivedSheafHomExactSupport_of_pushforward
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : DerivedCategoryB.IsBoundedBelow K) {Y : DerivedCategory X.Modules}
    (e : (modulePushforward
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).mapDerivedCategory.obj
        ((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).derivedSheafHomExactSupport.obj
          K) ≅ Y)
    (hY : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) Y) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent Z.ringCatSheaf)
      ((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion
        i).derivedSheafHomExactSupport.obj K) := by
  set S := DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i with hS
  refine ⟨S.isBoundedBelow_derivedSheafHomExactSupport_obj K hK, fun n ↦ ?_⟩
  refine isQuasicoherent_of_pushforward i _ ?_
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctor _ n).mapIso e).symm ≪≫
      (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
        (modulePushforward S.i) n).app (S.derivedSheafHomExactSupport.obj K)) (hY n)

/-- The direct image of `𝒪_Z` in `D(𝒪_X)` is the module `i_* 𝒪_Z` in degree zero. -/
def pushforwardDerivedStructureSheafIso :
    (DerivedCategory.singleFunctor X.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) ≅
      (modulePushforward
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).mapDerivedCategory.obj
          (RingedSite.derivedStructureSheaf (DCAG.SheafOfModules.ringedSite Z.sheaf)) :=
  (((modulePushforward
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion
          i).i).mapDerivedCategorySingleFunctor 0).app
      (SheafOfModules.unit Z.ringCatSheaf)).symm ≪≫
    (modulePushforward
      (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).mapDerivedCategory.mapIso
        (eqToIso (RingedSite.derivedStructureSheaf_eq_singleFunctor_obj
          (DCAG.SheafOfModules.ringedSite Z.sheaf)).symm)

/-- For a pseudo-coherent closed immersion `i : Z ⟶ X`, `i_* 𝒪_Z` is a pseudo-coherent object of
`D(𝒪_X)` ([Stacks, Tag 0AVX]). -/
theorem isPseudoCoherent_pushforward_derivedStructureSheaf (hi : PseudoCoherent i) :
    RingedSpace.IsPseudoCoherent (X := X.toRingedSpace)
      ((modulePushforward
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).mapDerivedCategory.obj
          (RingedSite.derivedStructureSheaf (DCAG.SheafOfModules.ringedSite Z.sheaf))) :=
  RingedSpace.IsPseudoCoherent.of_iso
    (X := X.toRingedSpace)
    (E := (DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)))
    ((pseudoCoherent_iff_isPseudoCoherent_pushforward_unit i).1 hi)
    (pushforwardDerivedStructureSheafIso i)

/-- For a pseudo-coherent closed immersion `i : Z ⟶ X`, `Rℋom(𝒪_Z, -)` maps `D⁺_QCoh(𝒪_X)` to
`D⁺_QCoh(𝒪_Z)`. -/
@[stacks 0A78 "part (1)"]
theorem derivedSheafHomExactSupport_mem_derivedCategoryBPlus (hi : PseudoCoherent i)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) K) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent Z.ringCatSheaf)
      ((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion
        i).derivedSheafHomExactSupport.obj K) :=
  derivedCategoryBPlus_derivedSheafHomExactSupport_of_pushforward i K hK.1
    ((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion
      i).derivedSheafHomExactSupportPushforwardNatIso.app K)
    (derivedCategoryB_derivedSheafHom_of_isPseudoCoherent X _ K
      (isPseudoCoherent_pushforward_derivedStructureSheaf i hi) hK)

end Scheme

end AlgebraicGeometry

end
