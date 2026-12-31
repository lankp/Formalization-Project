/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/PerfectDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImageProperSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support

/-!
# The derived direct image of a complex with proper support is pseudo-coherent

Let `S` be a Noetherian scheme, `f : X ⟶ S` locally of finite type and `E` an object of
`D^b_Coh(𝒪_X)` whose cohomology sheaves have support proper over `S`. Then `Rf_*E` is
pseudo-coherent. This is half of [Stacks, Tag 08EV]; the other half is on Tor dimension.

## Main results

* `isPseudoCoherent_of_derivedCategoryBBounded_isCoherent`: an object of `D^b_Coh(𝒪_S)` on a
  Noetherian scheme is pseudo-coherent.
* `isPseudoCoherent_derivedPushforward_of_isProperOver_supp`: the pseudo-coherence half of
  [Stacks, Tag 08EV].


## References

* [Stacks, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks, Tag 08CQ](https://stacks.math.columbia.edu/tag/08CQ)
* [Stacks, Tag 08EA](https://stacks.math.columbia.edu/tag/08EA)
* [Stacks, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks, Tag 08DE](https://stacks.math.columbia.edu/tag/08DE)
* [Stacks, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- An object of `D^b_Coh(𝒪_S)` on a Noetherian scheme `S` is pseudo-coherent. -/
theorem isPseudoCoherent_of_derivedCategoryBBounded_isCoherent (S : Scheme.{u}) [IsNoetherian S]
    (K : DerivedCategory S.Modules)
    (hK : DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent) K) :
    AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := S.toRingedSpace) K := by
  have hqc : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor S.Modules n).obj K).IsQuasicoherent := by
    intro n
    have := hK.2 n
    exact SheafOfModules.isQuasicoherent_of_isCoherent _
  exact (AlgebraicGeometry.isPseudoCoherent_iff_boundedAbove_coherent_homology S
    ⟨K, hqc⟩).2 ⟨hK.1.2, hK.2⟩

section DerivedPushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- [Stacks, Tag 08EV], the pseudo-coherence half of the conclusion. Let `S` be a Noetherian
scheme, `f : X ⟶ S` locally of finite type and `E` a bounded object of `D(𝒪_X)` whose cohomology
sheaves are coherent with support proper over `S`. Then `Rf_*E` is a pseudo-coherent object of
`D(𝒪_S)`. -/
theorem isPseudoCoherent_derivedPushforward_of_isProperOver_supp [IsNoetherian S]
    [LocallyOfFiniteType f] (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent)
    (hsupp : ∀ j : ℤ, IsProperOver f
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E),
        @SheafOfModules.isClosed_supp _ _ _ (hcoh j).isFiniteType⟩)
    (a b : ℤ) (hGE : E.IsGE a) (hLE : E.IsLE b) :
    AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj E) :=
  isPseudoCoherent_of_derivedCategoryBBounded_isCoherent S _
    (derivedCategoryBBounded_derivedPushforward_of_properSupp f E hcoh hsupp a b hGE hLE)

end DerivedPushforward

end DCAG.AlgebraicGeometry.ProperSupportCoherent
