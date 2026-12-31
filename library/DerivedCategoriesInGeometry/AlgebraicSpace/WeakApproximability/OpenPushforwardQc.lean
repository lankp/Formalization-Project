/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.OpenPushforward

/-!
# LP26 Lemma 5.7 as printed: `Rj_* : D_qc(U) ⥤ D_qc(X)` and its restrictions

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), **Lemma 5.7**
(`lem:qcqs_open_pushforward`): for `j : U ⟶ X` a quasi-compact open immersion of algebraic
spaces with `X` quasi-compact, the functor `Rj_* : D_qc(U) ⥤ D_qc(X)` preserves small coproducts
and there is `r ≥ 0` with `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}_qc(X)`; for every open `V ⊆ |U|` the same
holds for the restricted functor `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ V}(X)`.

## Main definitions

* `pushQcSupported`: the restriction `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)`.

## Main results

* `preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion`: **Lemma 5.7** as printed, for the
  functors between the full subcategories.

## Implementation notes

The proof uses Lipman's Proposition 3.9.2, Stacks 08F3, 08FA, 08FB and AxiomMath's
`AlgebraicGeometry.Space.preservesCoproducts_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse` and
`AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_quasicoherentDerivedSupportedOn`. `|X| ∖ V` is
`(j '' V)ᶜ`, the complement of the image of `V` under the points map of `j`. The `D(𝒪)` forms
(`push_of_isOpenImmersion`, `push_of_isOpenImmersion_supported`) are variants.

## References

* [LP26] Lemma 5.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F3, 08FA, 08FB.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.WeakApproximability

universe u

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)

/-- The restriction `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)` of `pushQc` (LP26 Lemma 5.7),
for `j` a quasi-compact open immersion and `V ⊆ |U|` open: it lands in `D_{qc,|X| ∖ j(V)}(X)` by
`push_dqcSupported`. -/
def pushQcSupported
    (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (V : Set (points B S hS U.1)) (hV : IsOpen V) :
    DqcZ U Vᶜ ⥤ DqcZ X (pointsMap B S hS U.1 j.hom '' V)ᶜ :=
  (quasicoherentDerivedSupportedOn X _).lift
    ((quasicoherentDerivedSupportedOn U Vᶜ).ι ⋙
      pushQc j hjqc (isQuasiSeparated_of_isOpenImmersion j hj))
    fun E ↦ (dqcSupported_iff.1 (push_dqcSupported j hj hjqc V hV
      (dqcSupported_iff.2 ⟨E.obj.property, E.property⟩))).2

/-- **Lemma 5.7** (`lem:qcqs_open_pushforward`).  Let `j : U ⟶ X` be a quasi-compact open
immersion of algebraic spaces with `X` quasi-compact.  Then

1. `Rj_* : D_qc(U) ⥤ D_qc(X)` (`pushQc`) preserves small (`Type u`-indexed) coproducts;
2. there is `r ≥ 0` with `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}_qc(X)`;
3. for every open `V ⊆ |U|`, the same statements hold for the restricted functor
   `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)` (`pushQcSupported`).

As in LP26: 1 is Stacks 08FB
(`AlgebraicGeometry.Space.preservesCoproducts_quasicoherentDerivedPushforward`), 2 is
`push_of_isOpenImmersion` (Lipman's Proposition 3.9.2 on an affine étale presentation of `X`), and 3
follows, the coproducts of `D_{qc,|U| ∖ V}(U)` being those of `D_qc(U)` (Stacks 08F3, the remark
before 0AED).

Source statement: Let $j\colon U \to X$ be a quasi-compact open immersion of algebraic spaces with
$X$ quasi-compact. Then $\mathbf{R}j_\ast\colon D_{\operatorname{qc}}(U) \to
D_{\operatorname{qc}}(X)$ preserves small coproducts. There is an integer $r\geq 0$ such that
\begin{displaymath} \mathbf{R}j_\ast D^{\leq 0}_{\operatorname{qc}}(U) \subseteq D^{\leq
r}_{\operatorname{qc}}(X). \end{displaymath} For any open subset $V\subseteq |U|$, the same
statements hold for the restricted functor $\mathbf{R}j_\ast\colon D_{\operatorname{qc},|U|\setminus
V}(U) \to D_{\operatorname{qc},|X|\setminus V}(X)$. -/
@[paper LP26 "lem:qcqs_open_pushforward"]
theorem preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hX : IsQuasiCompactSpace B S hS X.1) :
    ((∀ I : Type u, PreservesColimitsOfShape (Discrete I)
        (pushQc j hjqc (isQuasiSeparated_of_isOpenImmersion j hj))) ∧
      ∃ r : ℤ, 0 ≤ r ∧ ∀ E : (Dqc U).FullSubcategory, E.obj.IsLE 0 →
        ((pushQc j hjqc (isQuasiSeparated_of_isOpenImmersion j hj)).obj E).obj.IsLE r) ∧
    ∀ (V : Set (points B S hS U.1)) (hV : IsOpen V),
      (∀ I : Type u, PreservesColimitsOfShape (Discrete I)
        (pushQcSupported j hj hjqc V hV)) ∧
      ∃ r : ℤ, 0 ≤ r ∧ ∀ E : DqcZ U Vᶜ, E.obj.obj.IsLE 0 →
        ((pushQcSupported j hj hjqc V hV).obj
          E).obj.obj.IsLE r := by
  have hjqs := isQuasiSeparated_of_isOpenImmersion j hj
  obtain ⟨-, -, ⟨r, hr, hb⟩, -⟩ :=
    push_of_isOpenImmersion j
      hj hjqc hX
  have hcop : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) (pushQc j hjqc hjqs) :=
    fun I ↦ AlgebraicGeometry.Space.preservesCoproducts_quasicoherentDerivedPushforward B S hS j
      hjqc
      hjqs I
  refine ⟨⟨hcop, r, hr, fun E h0 ↦ hb E.obj E.property h0⟩, fun V hV ↦ ⟨fun I ↦ ?_,
    r, hr, fun E h0 ↦ hb E.obj.obj E.obj.property h0⟩⟩
  have := (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS)
    U.1 U.2
  have := AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_quasicoherentDerivedSupportedOn U Vᶜ
    hV.isClosed_compl I
  have h₁ : PreservesColimitsOfShape (Discrete I) (quasicoherentDerivedSupportedOn U Vᶜ).ι :=
    inferInstance
  have h₂ : PreservesColimitsOfShape (Discrete I)
      ((quasicoherentDerivedSupportedOn U Vᶜ).ι ⋙ pushQc j hjqc hjqs) :=
    @comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ _ h₁ (hcop I)
  have : PreservesColimitsOfShape (Discrete I)
      (pushQcSupported j hj hjqc V hV ⋙
        (quasicoherentDerivedSupportedOn X _).ι) :=
    @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
      (ObjectProperty.liftCompιIso
        (quasicoherentDerivedSupportedOn X (pointsMap B S hS U.1 j.hom '' V)ᶜ)
        ((quasicoherentDerivedSupportedOn U Vᶜ).ι ⋙ pushQc j hjqc hjqs) _).symm h₂
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (quasicoherentDerivedSupportedOn X _).ι

end DCAG.WeakApproximability
