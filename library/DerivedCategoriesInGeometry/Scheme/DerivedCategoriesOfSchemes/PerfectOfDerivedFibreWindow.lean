/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectOfDerivedFibreWindow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpenUniversal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorTorAmplitudeOver
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.ConstructionsOfSchemes.DevissageNoetherian.EmptySupportVanishing
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Comparison
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.StalkExactness
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.InverseSystemsOnASpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import Preliminaries.Categories.Functor.IsIsoMapOfHypothesis
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.AffineAvatar
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OpenCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforwardBaseChange

/-!
# A pseudo-coherent complex with bounded derived fibres is perfect

Let `X` be a scheme and `E` a pseudo-coherent object of `D(𝒪_X)`. If at every point `x ∈ X` the
derived fibre `E ⊗ᴸ κ(x)` has no cohomology outside a fixed window `[a, b]`, then `E` is perfect.
On an affine open `Spec A ⊆ X` the object `E` is `M̃` for a pseudo-coherent `M ∈ D(A)`
(Stacks 08E8); the derived fibres of `M` are those of `E` (Stacks 0BDI's base change of the
derived-fibre Betti numbers), so `M` is perfect by the fibre criterion Stacks 068V, hence so is
`M̃` (Stacks 08EB), and perfectness is local (Stacks 08CM).

## References

* [Stacks Project, Tag 068V](https://stacks.math.columbia.edu/tag/068V)
* [Stacks Project, Tag 08EB](https://stacks.math.columbia.edu/tag/08EB)
* [Stacks Project, Tag 0BDI](https://stacks.math.columbia.edu/tag/0BDI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.AlgebraicGeometry.RelativelyPerfectProperPushforward
  (derivedRestrictIsoStandardPullback)
open CochainComplex.DerivedExtensionScalars

universe u

namespace DCAG.Perfect

/-- The cohomology of the derived fibre of a pseudo-coherent object of `D(R)` at a prime is
finite dimensional: the derived fibre is pseudo-coherent over the residue field, represented by a
bounded above complex of finite dimensional vector spaces. -/
theorem finiteDimensional_derivedFibreHomology {R : Type u} [CommRing R] (p : Ideal R)
    [p.IsPrime] (K : @DerivedCategory (ModuleCat.{u} R) _ _ (HasDerivedCategory.standard _))
    (hK : @DCAG.PseudoCoherence.IsPseudoCoherent _ _ (_) K)
    (j : ℤ) :
    FiniteDimensional p.ResidueField (derivedFibreHomology.{u, u} p K j) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (ModuleCat.{u} p.ResidueField)
  obtain ⟨E, hE, ⟨e⟩⟩ :=
    DCAG.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap R p.ResidueField)) hK
  have hX : FiniteDimensional p.ResidueField (E.X j) := (hE.finiteFree j).1
  have hcyc : FiniteDimensional p.ResidueField (E.cycles j) :=
    FiniteDimensional.of_injective (ModuleCat.Hom.hom (E.iCycles j))
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  let ι := ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} p.ResidueField) j).app E).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} p.ResidueField) j).mapIso e
  exact Module.Finite.of_surjective (ι.toLinearEquiv.toLinearMap ∘ₗ (E.homologyπ j).hom)
    (ι.toLinearEquiv.surjective.comp ((ModuleCat.epi_iff_surjective _).1 inferInstance))

end DCAG.Perfect

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The derived pullback at the standard model of the derived categories, the model at which the
derived-fibre Betti numbers of this development are stated. -/
local notation "𝕃 " f:max => @derivedPullback _ _ f (HasDerivedCategory.standard _)
  (HasDerivedCategory.standard _) _

/-- **Perfectness is local, tested on the spectra of affine opens.** An object of `D(𝒪_X)` whose
derived pullback along `Spec Γ(X, W) ⟶ X` is perfect for every affine open `W` is perfect (all
at the standard model of the derived categories, the model of
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback`). -/
theorem isPerfect_of_forall_isAffineOpen_fromSpec
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _))
    (h : ∀ (W : X.Opens) (hW : IsAffineOpen W),
      @RingedSpace.IsPerfect (Spec Γ(X, W)).toRingedSpace (HasDerivedCategory.standard _)
        ((𝕃 hW.fromSpec.toLRSHom.toShHom).obj K)) :
    @RingedSpace.IsPerfect X.toRingedSpace (HasDerivedCategory.standard _) K := by
  refine (PerfectApproximation.isPerfect_standard_iff K).2
    (DCAG.Duality.OpenImmersion.isPerfect_of_forall_exists_isPerfect_derivedRestrict _
      fun y => ?_)
  obtain ⟨W, hW, hyW, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show y ∈ (⊤ : X.Opens) from trivial)
  have hW' : IsAffineOpen W := hW
  have : IsOpenImmersion hW'.fromSpec := hW'.isOpenImmersion_fromSpec
  exact ⟨Spec Γ(X, W), hW'.fromSpec, inferInstance, hW.primeIdealOf ⟨y, hyW⟩,
    hW'.fromSpec_primeIdealOf ⟨y, hyW⟩,
    @DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (Spec Γ(X, W)).toRingedSpace
      (Scheme.Modules.hasDerivedCategory _) _ _
      (derivedRestrictIsoStandardPullback hW'.fromSpec K).symm
      ((PerfectApproximation.isPerfect_standard_iff _).1 (h W hW'))⟩

end AlgebraicGeometry.Scheme.Modules
