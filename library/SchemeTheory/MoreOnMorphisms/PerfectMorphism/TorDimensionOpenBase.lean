/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/TorDimensionOpenBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardOpenBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import Preliminaries.CohomologyOfSheaves.RestrictTarget
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative

/-!
# Locally finite Tor dimension of a derived direct image

An object of the derived category of a scheme `S` has locally finite Tor dimension if its
restrictions to all affine opens have finite Tor dimension. The restriction of `Rf_*E` to an open
`V` of `S` is the derived direct image of the restriction of `E` to `f⁻¹V`.

## Main results

* `hasTorAmplitude_restrictModules_iff_restrictFunctor` and
  `hasFiniteTorDimension_restrictModules_iff_restrictFunctor`: the restrictions of modules on ringed
  spaces and on schemes to an open have the same Tor amplitude.
* `locallyHasFiniteTorDimension_of_forall_affineOpen_restrictFunctor`
* `locallyHasFiniteTorDimension_derivedPushforward_of_forall_affineOpen`: `Rf_*E` has locally finite
  Tor dimension if the derived direct images over all affine opens of `S` have finite Tor dimension.

## References

* [Stacks Project, Definition 20.48.1 (Tag 08CG)](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Lemma 20.32.4 (Tag 08FE)](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Lemma 37.61.13 (Tag 0B6G)](https://stacks.math.columbia.edu/tag/0B6G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open StrictlyPerfect AlgebraicGeometry
open DCAG.Cohomology.TorAmplitude

universe u

namespace DCAG.AlgebraicGeometry.PerfectProperDirectImage

attribute [local instance] HasDerivedCategory.standard

/-! ### The two spellings of restriction to an open subscheme, on Tor amplitude -/

/-- The restriction of `E` to `V` as a module on a ringed space has Tor amplitude in `[a, b]` if and
only if its restriction as a module on a scheme has. -/
theorem hasTorAmplitude_restrictModules_iff_restrictFunctor (S : Scheme.{u}) (V : S.Opens)
    (E : DerivedCategory S.Modules) (a b : ℤ) :
    HasTorAmplitude (S.toRingedSpace.restrict V.isOpenEmbedding)
        ((RingedSpace.restrictModules S.toRingedSpace V).mapDerivedCategory.obj E)
        a b ↔
      HasTorAmplitude (S.toRingedSpace.restrict V.isOpenEmbedding)
        ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj E) a b := by
  have e := (RingedSpace.derivedRestrictModulesIsoRestrictFunctor S V).app E
  exact ⟨fun h ↦ HasTorAmplitude.of_iso
      (X := S.toRingedSpace.restrict V.isOpenEmbedding) h e.symm,
    fun h ↦ HasTorAmplitude.of_iso
      (X := S.toRingedSpace.restrict V.isOpenEmbedding) h e⟩

/-- The restriction of `E` to `V` as a module on a ringed space has finite Tor dimension if and only
if its restriction as a module on a scheme has. -/
theorem hasFiniteTorDimension_restrictModules_iff_restrictFunctor (S : Scheme.{u}) (V : S.Opens)
    (E : DerivedCategory S.Modules) :
    HasFiniteTorDimension (S.toRingedSpace.restrict V.isOpenEmbedding)
        ((RingedSpace.restrictModules S.toRingedSpace
          V).mapDerivedCategory.obj E) ↔
      HasFiniteTorDimension (S.toRingedSpace.restrict V.isOpenEmbedding)
        ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj E) :=
  ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, (hasTorAmplitude_restrictModules_iff_restrictFunctor S V E a b).1 h⟩,
    fun ⟨a, b, h⟩ ↦ ⟨a, b, (hasTorAmplitude_restrictModules_iff_restrictFunctor S V E a b).2 h⟩⟩

/-! ### Locally finite Tor dimension on the affine opens -/

/-- An object of `D(𝒪_Y)` on a scheme is of locally finite Tor dimension as soon as its restriction
along `V.ι` has finite Tor dimension for every affine open `V` of `Y`. -/
theorem locallyHasFiniteTorDimension_of_forall_affineOpen_restrictFunctor (Y : Scheme.{u})
    (E : DerivedCategory Y.Modules)
    (h : ∀ V : Y.affineOpens,
      HasFiniteTorDimension (Y.toRingedSpace.restrict (V : Y.Opens).isOpenEmbedding)
        ((Scheme.Modules.restrictFunctor (V : Y.Opens).ι).mapDerivedCategory.obj E)) :
    LocallyHasFiniteTorDimension Y.toRingedSpace E :=
  ⟨Y.affineOpens, fun V ↦ (V : Y.Opens), iSup_affineOpens_eq_top Y,
    fun V ↦ (hasFiniteTorDimension_restrictModules_iff_restrictFunctor Y (V : Y.Opens) E).2 (h V)⟩

/-- Let `f : X ⟶ S` be a morphism of schemes and let `E` be an object of `D(𝒪_X)`. If
for every affine open `V ⊆ S` the object `R(f|_V)_*(E|_{f^{-1}V})` has finite Tor dimension on `V`,
then `Rf_*E` is of locally finite Tor dimension on `S`. -/
theorem locallyHasFiniteTorDimension_derivedPushforward_of_forall_affineOpen
    {X S : Scheme.{u}} (f : X ⟶ S) (E : DerivedCategory X.Modules)
    (h : ∀ V : S.affineOpens,
      HasFiniteTorDimension (S.toRingedSpace.restrict (V : S.Opens).isOpenEmbedding)
        ((schemeDerivedPushforward (f ∣_ (V : S.Opens))).obj
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).mapDerivedCategory.obj E))) :
    LocallyHasFiniteTorDimension S.toRingedSpace ((derivedPushforwardModules f).obj E) :=
  locallyHasFiniteTorDimension_of_forall_affineOpen_restrictFunctor S _ fun V ↦ by
    obtain ⟨a, b, hab⟩ := h V
    exact ⟨a, b, HasTorAmplitude.of_iso
      (X := S.toRingedSpace.restrict (V : S.Opens).isOpenEmbedding) hab
      (schemeDerivedPushforwardRestrictOpensIso f (V : S.Opens) E)⟩

end DCAG.AlgebraicGeometry.PerfectProperDirectImage
