/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectOfDerivedFibreWindow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.SingleDegreeFibre
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforwardBaseChange
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama

/-!
# Derived fibres of pseudo-coherent complexes, and perfectness on affine opens

## Main results

* `finiteDimensional_derivedFibreHomology`: the cohomology of the derived fiber of a
  pseudo-coherent object of `D(R)` at a prime is finite dimensional over the residue field.
* `isPerfect_of_forall_isAffineOpen_fromSpec`: an object of `D(𝒪_X)` is perfect if its derived
  pullback to `Spec Γ(X, W)` is, for every affine open `W`.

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

/-- The cohomology of the derived fiber of a pseudo-coherent object of `D(R)` at a prime is finite
dimensional. -/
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

/-- The derived pullback at the standard model of the derived categories. -/
local notation "𝕃 " f:max => @derivedPullback _ _ f (HasDerivedCategory.standard _)
  (HasDerivedCategory.standard _) _

/-- An object of `D(𝒪_X)` whose derived pullback along `Spec Γ(X, W) ⟶ X` is perfect for every
affine open `W` is perfect, at the standard model of the derived categories. -/
theorem isPerfect_of_forall_isAffineOpen_fromSpec
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _))
    (h : ∀ (W : X.Opens) (hW : IsAffineOpen W),
      @RingedSpace.IsPerfect (Spec Γ(X, W)).toRingedSpace (HasDerivedCategory.standard _)
        ((𝕃 hW.fromSpec.toLRSHom.toShHom).obj K)) :
    @RingedSpace.IsPerfect X.toRingedSpace (HasDerivedCategory.standard _) K := by
  refine (PerfectApproximation.isPerfect_standard_iff K).2
    (DCAG.Duality.OpenImmersion.isPerfect_of_forall_exists_isPerfect_derivedRestrict _
      fun y ↦ ?_)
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
