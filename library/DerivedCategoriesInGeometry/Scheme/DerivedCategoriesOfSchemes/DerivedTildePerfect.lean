/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedTildePerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeTorAmplitude
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.MoreOnAlgebra.Perfect.ModelIndependence
import Preliminaries.Tags.StacksAttribute

/-!
# Perfect and pseudo-coherent objects on an affine scheme

Let `R` be a commutative ring. An object of `D(R)` is pseudo-coherent, respectively perfect, if and
only if the associated object of `D(𝒪_{Spec R})` is.

## Main results

* `AlgebraicGeometry.isPseudoCoherent_mapDerivedCategory_tilde_iff`: pseudo-coherent objects.
* `AlgebraicGeometry.isPerfect_tilde_iff`: perfect objects.
* `AlgebraicGeometry.isPerfect_tilde_iff_of_model`: perfect objects, for any choice of the derived
  categories.

## References

* [Stacks Project, Tag 08EB](https://stacks.math.columbia.edu/tag/08EB)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 08E9](https://stacks.math.columbia.edu/tag/08E9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open StrictlyPerfect
open DCAG.TorAmplitude (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical
  hasTorAmplitudeCanonical_iff_hasFlatRepresentative)

universe u

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

attribute [local instance] HasDerivedCategory.standard

/-- Every object of `D(R)` is the class of a complex. -/
private theorem exists_complex_iso [HasDerivedCategory.{_} (ModuleCat.{u} R)]
    (M : DerivedCategory (ModuleCat.{u} R)) :
    ∃ K : CochainComplex (ModuleCat.{u} R) ℤ, Nonempty (DerivedCategory.Q.obj K ≅ M) :=
  ⟨DerivedCategory.Q.objPreimage M, ⟨DerivedCategory.Q.objObjPreimageIso M⟩⟩

/-- An object of `D(R)` is pseudo-coherent if and only if the associated object of `D(𝒪_{Spec R})`
is ([Stacks, Tag 08E7]). -/
theorem isPseudoCoherent_mapDerivedCategory_tilde_iff (M : DerivedCategory (ModuleCat.{u} R)) :
    AlgebraicGeometry.RingedSpace.IsPseudoCoherent
        (X := (Spec R).toRingedSpace) ((tilde.functor R).mapDerivedCategory.obj M) ↔
      DCAG.PseudoCoherence.IsPseudoCoherent M := by
  obtain ⟨K, ⟨eK⟩⟩ := exists_complex_iso M
  have eT : (tilde.functor R).mapDerivedCategory.obj M ≅
      DerivedCategory.Q.obj (tildeComplexMod K) :=
    (tilde.functor R).mapDerivedCategory.mapIso eK.symm ≪≫
      (tilde.functor R).mapDerivedCategoryFactors.app K
  refine Iff.trans ⟨fun h ↦ h.of_iso eT, fun h ↦ h.of_iso eT.symm⟩
    (Iff.trans (AlgebraicGeometry.RingedSpace.isPseudoCoherent_tilde_iff (A := (R : Type u)) K) ?_)
  exact ⟨fun ⟨E, hE, ⟨e⟩⟩ ↦ ⟨E, hE, ⟨e ≪≫ eK⟩⟩, fun ⟨E, hE, ⟨e⟩⟩ ↦ ⟨E, hE, ⟨e ≪≫ eK.symm⟩⟩⟩

/-- An object of `D(R)` is perfect if and only if the associated object of `D(𝒪_{Spec R})` is. -/
@[stacks 08EB]
theorem isPerfect_tilde_iff (M : DerivedCategory (ModuleCat.{u} R)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect
        ((tilde.functor R).mapDerivedCategory.obj M) ↔
      DCAG.Perfect.IsPerfect M :=
  Iff.trans
    (DCAG.Cohomology.TorAmplitude.isPerfect_iff_isPseudoCoherent_and_locallyHasFiniteTorDimension
      (X := (Spec R).toRingedSpace) ((tilde.functor R).mapDerivedCategory.obj M))
    (Iff.trans
      (and_congr (isPseudoCoherent_mapDerivedCategory_tilde_iff M)
        (Iff.trans
          (AffineRelativeTorAmplitude.locallyHasFiniteTorDimension_iff_hasFiniteTorDimension
            (X := (Spec R).toRingedSpace) ((tilde.functor R).mapDerivedCategory.obj M))
          (Iff.trans (hasFiniteTorDimension_tilde_iff M)
            (Iff.trans
              (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical _ M)
              (exists_congr fun a ↦ exists_congr fun b ↦
                hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ M a b)))))
      (DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension M).1.symm)

/-- The class of a complex of `R`-modules is perfect if and only if that of the associated complex
is. -/
theorem isPerfect_tildeComplex_iff (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect
        (X := (Spec R).toRingedSpace) (DerivedCategory.Q.obj (tildeComplexMod M)) ↔
      DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj M) := by
  have e := (tilde.functor R).mapDerivedCategoryFactors.app M
  exact Iff.trans ⟨fun h ↦ DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
      (X := (Spec R).toRingedSpace) e.symm h,
    fun h ↦ DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
      (X := (Spec R).toRingedSpace) e h⟩ (isPerfect_tilde_iff (DerivedCategory.Q.obj M))

end AlgebraicGeometry

/-! ### Any choice of the derived categories -/

namespace AlgebraicGeometry

universe w w'

variable {R : CommRingCat.{u}}

/-- For any choice of the derived categories, an object of `D(R)` is perfect if and only if the
associated object of `D(𝒪_{Spec R})` is. -/
@[stacks 08EB]
theorem isPerfect_tilde_iff_of_model [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    [hS : HasDerivedCategory.{w'} (Spec R).Modules] (M : DerivedCategory (ModuleCat.{u} R)) :
    @DCAG.Cohomology.PerfectComplexes.IsPerfect (Spec R).toRingedSpace hS
        ((tilde.functor R).mapDerivedCategory.obj M) ↔
      DCAG.Perfect.IsPerfect M := by
  obtain ⟨K, ⟨eK⟩⟩ := exists_complex_iso M
  have eT : (@DerivedCategory.Q (Spec R).Modules _ _ hS).obj (tildeComplexMod K) ≅
      (tilde.functor R).mapDerivedCategory.obj M :=
    ((tilde.functor R).mapDerivedCategoryFactors.app K).symm ≪≫
      (tilde.functor R).mapDerivedCategory.mapIso eK
  refine Iff.trans ?_ (Iff.trans (isPerfect_tildeComplex_iff K) ?_)
  · exact DCAG.Cohomology.PerfectComplexes.isPerfect_iff_of_model _ _ eT (Iso.refl _)
  · exact DCAG.Perfect.isPerfect_iff_of_model _ _ (Iso.refl _) eK

end AlgebraicGeometry

end
