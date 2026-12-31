/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.GlobalSectionsFromSpec
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChange
public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.Different.Formula.SquarePresentation
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.CommutativeAlgebra.Flat.MittagLeffler
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Module.Localization.UniversalInjectivity
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.Construction
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.Units
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.DeRhamCohomology.FormsTrace.AffineSquare
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule
public import SchemeTheory.DiscriminantsAndDifferents.SyntomicFibres
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.Divisors.RelativeProjFlat.Basic
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import SchemeTheory.MoreOnFlatness.Flattening.LocalizedModuleComp
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.MoreOnMorphisms.Pushout.ClosedImmersionIntegral
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally
public import SchemeTheory.MorphismsOfSchemes.Smooth.LocusBaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberCriterion
public import SchemeTheory.MorphismsOfSchemes.Unramified.FiberCriterion
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.Schemes.QuasiCoherent.TildeTensorSections
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.StructureSheafChart

/-!
# The sheaf Ext of the structure sheaf of a closed subscheme

For a closed immersion $i \colon Z \to Y$ into a locally Noetherian scheme, the sheaves
$\mathcal{E}xt^q(Ri_*\mathcal{O}_Z, Ri_*\mathcal{O}_Z)$ are coherent and annihilated by the ideal
sheaf of $Z$, as used in the proof of [Lan26l, Lemma 5.2] (`lem:global_hoch`) for the diagonal.

## Main results

* `annihilatedByKer_derivedSheafExt_derivedPushforwardStructureSheaf` (namespace
  `DCAG.CompleteIntersection`): $\mathcal{E}xt^q(Ri_*\mathcal{O}_Z, Ri_*\mathcal{O}_Z)$ is
  annihilated by the ideal sheaf of $Z$.

## Implementation notes

The derived categories are the standard model.  Annihilation by the ideal sheaf is AxiomMath's
`DCAG.ClosedImmersion.AnnihilatedByKer`.

## References

* [Lan26l], Lemma 5.2 (`lem:global_hoch`)
* [Stacks, Tag 0A66]
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {Z Y : Scheme.{u}} (i : Z ⟶ Y)

section Chart

variable {S B : CommRingCat.{u}} (j : Spec S ⟶ Y) [IsOpenImmersion j] (φ : S ⟶ B)
  (j' : Spec B ⟶ Z) [IsOpenImmersion j'] (sq : IsPullback j' (Spec.map φ) i j)

include j' sq in
/-- In the situation of `derivedSectionsChartStructureSheafIso` with
$S \to B$ surjective and $Y$ locally Noetherian, the $S$-module
$\Gamma(U, \mathcal{E}xt^q(Ri_*\mathcal{O}_Z, Ri_*\mathcal{O}_Z)) \cong
\operatorname{Ext}^q_S(B, B)$ is annihilated by the kernel of $S \to B$: this Ext is the
cohomology of a complex of homomorphisms from finite free $S$-modules into $B$
([Stacks, Tag 0A66]). -/
theorem ker_le_annihilator_sections_derivedSheafExt_structureSheaf [IsLocallyNoetherian Y]
    [IsClosedImmersion i] (hφ : Function.Surjective φ.hom) (q : ℤ) :
    RingHom.ker φ.hom ≤ Module.annihilator S
      ((globalSectionsOver (𝟙 (Spec S))).obj ((Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt Y.sheaf (derivedPushforwardStructureSheaf i)
          (derivedPushforwardStructureSheaf i) q))) := by
  have := isNoetherianRing_of_isOpenImmersion_spec S j
  have hD := derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf i
  let N := (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B)
  have : Module.Finite S N := by
    let l : S →ₗ[S] N := LinearMap.toSpanSingleton S N (1 : B)
    exact .of_surjective l fun b ↦ (hφ b).imp fun s hs ↦ (mul_one (φ.hom s)).trans hs
  let e := globalSectionsDerivedSheafExtIso _ _ hD hD S j q ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) q).mapIso
      ((DCAG.DerivedHom.derivedHomAdjunction (R := S)).hom.mapIso
        (Iso.prod (derivedSectionsChartStructureSheafIso i j φ j' sq).symm.op
          (derivedSectionsChartStructureSheafIso i j φ j' sq)))
  refine le_trans (fun s hs ↦ Module.mem_annihilator.2 fun b ↦ ?_)
    ((DCAG.DerivedHom.annihilator_le_annihilator_homology_derivedHom_single S N N q).trans
      e.toLinearEquiv.annihilator_eq.ge)
  exact (congrArg (· * (show B from b)) (RingHom.mem_ker.1 hs)).trans (zero_mul _)

end Chart

/-- For a closed immersion $i \colon Z \to Y$ into a locally Noetherian scheme and every $q$, the
sheaf $\mathcal{E}xt^q(Ri_*\mathcal{O}_Z, Ri_*\mathcal{O}_Z)$ is annihilated by the ideal sheaf of
$Z$.  The case of the diagonal and $q = 2$ is a step of the proof of [Lan26l, Lemma 5.2]
(`lem:global_hoch`). -/
theorem annihilatedByKer_derivedSheafExt_derivedPushforwardStructureSheaf
    [IsLocallyNoetherian Y] [IsClosedImmersion i] (q : ℤ) :
    DCAG.ClosedImmersion.AnnihilatedByKer i
      (DCAG.SheafOfModules.derivedSheafExt Y.sheaf (derivedPushforwardStructureSheaf i)
        (derivedPushforwardStructureSheaf i) q) := by
  let M : Y.Modules := DCAG.SheafOfModules.derivedSheafExt Y.sheaf
    (derivedPushforwardStructureSheaf i) (derivedPushforwardStructureSheaf i) q
  refine (DCAG.ClosedImmersion.annihilatedByKer_iff_ker_ideal i M).2 fun V s hs m ↦ ?_
  have hV : IsAffineOpen V.1 := V.2
  have hV' : IsAffineOpen (i ⁻¹ᵁ V.1) := hV.preimage i
  have h := ker_le_annihilator_sections_derivedSheafExt_structureSheaf i hV.fromSpec (i.app V.1)
    hV'.fromSpec (isPullback_fromSpec i hV hV') (i.app_surjective V.1 hV) q
    (RingHom.mem_ker.2 (RingHom.mem_ker.1 (i.ideal_ker_le V hs)))
  have : IsIso (homOfLE hV.fromSpec_image_top.le) :=
    ⟨homOfLE hV.fromSpec_image_top.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine (ConcreteCategory.bijective_of_isIso
    (M.presheaf.map (homOfLE hV.fromSpec_image_top.le).op)).1 ?_
  exact (smul_globalSectionsOver_restrictFunctor_fromSpec hV M s m).trans
    ((Module.mem_annihilator.1 h _).trans (map_zero _).symm)

end DCAG.CompleteIntersection
