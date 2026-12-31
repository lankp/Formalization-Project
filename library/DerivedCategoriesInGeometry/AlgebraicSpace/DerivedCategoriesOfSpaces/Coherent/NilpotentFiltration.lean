/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOnSites.Slice.FlatLocality
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import Preliminaries.Tags.Attribute
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ClosedImmersionCoherentEquivalence
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.IdealPowerGradedFamily
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedSubspacePoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import SchemeTheory.Divisors.AssociatedPoints.Vanishing

/-!
# The filtration of a coherent module supported on a closed subspace

Let `ι : W ⟶ V` be a closed immersion into a Noetherian algebraic space with ideal `I`.  A coherent
module `F` on `V` with support in `W` is killed by a power of `I`, and the submodules `Iʲ F` form a
finite filtration whose subquotients are direct images of coherent modules on `W`.

## Main results

* `DCAG.AlgebraicSpace.exists_filtration_of_supportOfSheaf_subset`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma A.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04CJ, 07UK.

## Tags

coherent module, support, closed immersion, dévissage
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W V : AlgebraicSpaces B S hS}

/-- **Lemma A.9** (`lem:appendix-generation-nilpotent`).  Let `ι : W ⟶ V` be a closed immersion
into a Noetherian algebraic space with ideal `I`, and let `F` be a coherent `𝒪_V`-module with
support in the image of `ι`.  Then `Iⁿ F = 0` for some `n ≥ 1`, and `F` has a filtration
`F = F₀ ⊇ F₁ ⊇ ⋯ ⊇ Fₙ = 0` by coherent submodules such that each `Fⱼ / Fⱼ₊₁` is the direct image of
a coherent `𝒪_W`-module.

Source statement: "Let $V$ be a Noetherian algebraic space and $\iota\colon W \to V$ be a closed
immersion with ideal $\mathcal{I}$.  Suppose that $\mathcal{F}$ is a coherent $\mathcal{O}_V$-module
supported in $|\iota|(|W|)$.  Then $\mathcal{I}^n\mathcal{F} = 0$ for some $n \geq 1$.  Moreover,
$\mathcal{F}$ has a filtration
$\mathcal{F} = \mathcal{F}_0 \supseteq \mathcal{F}_1 \supseteq \cdots \supseteq \mathcal{F}_n = 0$
by coherent submodules such that $\mathcal{F}_j/\mathcal{F}_{j+1} \cong \iota_\ast\mathcal{G}_j$ for
coherent $\mathcal{O}_W$-modules $\mathcal{G}_j$."

The filtration is indexed by all `j : ℕ`; it is zero from the index `n` on.  The proof rests on
AxiomMath's `exists_idealPowSmul_eq_bot_iff_supportOfSheaf_subset_idealZeroLocus`
([Stacks, Tag 07UK]) and `exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal`
([Stacks, Tag 04CJ]). -/
@[paper Lan26m "lem:appendix-generation-nilpotent"]
theorem exists_filtration_of_supportOfSheaf_subset (hV : IsNoetherianSpace V) (ι : W ⟶ V)
    (hι : IsClosedImmersion B S hS ι.hom) {F : Space.Modules.{u, u} B S hS V.1 V.2}
    (hF : IsCoherent B S hS V.1 V.2 F)
    (hs : supportOfSheaf B S hS V.1 ((SheafOfModules.toSheaf _).obj F) ⊆ Set.range (ptsMap ι)) :
    ∃ n : ℕ, 1 ≤ n ∧ idealPowSubmodule (kernelIdealSheaf B S hS ι) n F = ⊥ ∧
      ∃ (Fil : ℕ → F.Submodule) (hFil : ∀ j, Fil (j + 1) ≤ Fil j), Fil 0 = ⊤ ∧ Fil n = ⊥ ∧
        ∀ j, IsCoherent B S hS V.1 V.2 (Fil j).toSheafOfModules ∧
          ∃ G : Space.Modules.{u, u} B S hS W.1 W.2, IsCoherent B S hS W.1 W.2 G ∧
            Nonempty (cokernel (DCAG.SheafOfModules.Submodule.homOfLE (hFil j)) ≅
              (modulePushforward B S hS ι).obj G) := by
  let I : IdealSheaves B S hS V.1 V.2 := kernelIdealSheaf B S hS ι
  have hI := isQuasicoherentOnSite_kerIdeal_structureSharp B S hS ι hι
  have : Fact (HasEtaleLocalProperty B S hS V.1 fun T : Scheme.{u} ↦ IsLocallyNoetherian T) :=
    ⟨hV.2.2⟩
  have hW : IsNoetherianSpace W := BaseChange.isNoetherianSpace_of_isProperHom ι hV
    (isProper_of_isClosedImmersion B S hS W.2 V.2 ι.hom hι)
  obtain ⟨n, hn⟩ := (exists_idealPowSmul_eq_bot_iff_supportOfSheaf_subset_idealZeroLocus B S hS
    V hV F hF I hI).2
      (hs.trans (range_pointsMap_subset_idealZeroLocus_kerIdeal B S hS ι hι))
  have hn' : idealPowSubmodule I (n + 1) F = ⊥ :=
    le_bot_iff.1 ((idealPowSubmodule_succ_le I n F).trans hn.le)
  have hc (k : ℕ) : IsCoherent B S hS V.1 V.2 (idealPowModule I k F) :=
    isCoherent_idealPowModule_of_isQuasicoherentOnSite B S hS V.1 V.2 I k F hF hI
  refine ⟨n + 1, Nat.le_add_left 1 n, hn', fun j ↦ idealPowSubmodule I j F,
    fun j ↦ idealPowSubmodule_succ_le I j F, DCAG.Sites.idealPowSmul_zero I ⊤, hn', fun j ↦
      ⟨hc j, ?_⟩⟩
  let g := DCAG.SheafOfModules.Submodule.homOfLE (idealPowSubmodule_succ_le I j F)
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal B S hS
    hW.2.2 ι hι (cokernel g) (isCoherent_cokernel B S hS V.1 V.2 (hc (j + 1)) (hc j) g)
      fun A a ha m ↦ smul_idealPowGradedPiece_eq_zero I F j A a ha m
  exact ⟨G, hG, ⟨e.symm⟩⟩

end DCAG.AlgebraicSpace
