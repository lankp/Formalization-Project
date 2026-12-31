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
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesProperties
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed
public import Preliminaries.DerivedCategories.BoundedOnWeakSerre
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Affine
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Basic

/-!
# Relative perfectness tested on quasi-coherent modules

GL26, **Remark 4.2 (3)** (`rmk:relative_perfects3`): for a morphism `f : Y ⟶ X` of algebraic
spaces, an object `E ∈ D_qc(Y)` is `f`-perfect if and only if there is one interval `[a, b]`
outside which the cohomology sheaves of `E ⊗^L Lf^*M` vanish, for every quasi-coherent
`𝒪_X`-module `M`.

## Main results

* `DCAG.RelativelyPerfect.isRelativelyPerfect_iff_exists_bounds`: Remark 4.2 (3).
* `DCAG.RelativelyPerfect.Dbqc_isTriangulated`: `D^b_qc(X)` is a triangulated subcategory of
  `D(X)`.
* `DCAG.RelativelyPerfect.dbqc_singleFunctor_obj`: a quasi-coherent module placed in one
  degree lies in `D^b_qc(X)`.

## Implementation notes

Both directions are the abstract statement
`DerivedCategory.forall_derivedCategoryBBounded_map_obj_iff` for the triangulated functor
`E ⊗^L Lf^*` and the quasi-coherent modules on `X` and `Y`, which are weak Serre subcategories
closed under direct sums (Stacks 03M1).

* If `E` is `f`-perfect and no interval works, choose for each `n` a quasi-coherent `M_n` with
  cohomology of `E ⊗^L Lf^*M_n` outside `[-n, n]`.  The direct sum `M = ⊕ M_n` is quasi-coherent,
  so `E ⊗^L Lf^*M` is bounded, by an interval `[a, b]`.  Each `M_n` is a retract of `M`, so the
  cohomology of `E ⊗^L Lf^*M_n` vanishes outside `[a, b]` too, which fails for
  `n > max(|a|, |b|)`.
* If an interval works, every `B ∈ D^b_qc(X)` is finitely built by its cohomology sheaves
  ([GVLMRP25, Lemma 2.5]), so `E ⊗^L Lf^*B` is finitely built by the objects `E ⊗^L Lf^*H^i(B)`,
  which lie in the thick subcategory `D^b_qc(Y)`.

## References

* [GL26] Remark 4.2 (3)
* [GVLMRP25] Lemma 2.5
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- `D^b_qc(X)` is a triangulated subcategory of `D(X)`: AxiomMath's
`DerivedCategoryB.derivedCategoryBBounded_isTriangulated` for the weak Serre subcategory of
quasi-coherent modules (Stacks 03M1). -/
theorem Dbqc_isTriangulated (X : AlgebraicSpaces B S hS) : (Dbqc X).IsTriangulated :=
  DerivedCategoryB.derivedCategoryBBounded_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite X)

/-- A quasi-coherent `𝒪_X`-module placed in a single degree lies in `D^b_qc(X)`. -/
theorem dbqc_singleFunctor_obj {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : qcoh X M) (n : ℤ) :
    Dbqc X ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj M) :=
  (Perfectness.dbqc_iff _).2 ⟨⟨n, n,
    (inferInstance : ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj
      M).IsGE n),
    (inferInstance : ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj
      M).IsLE n)⟩,
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _ (isWeakSerre_isQuasicoherentOnSite X) n
      hM⟩

/-- **Remark 4.2 (3)** (`rmk:relative_perfects3`): an object `E ∈ D_qc(Y)` is `f`-perfect if and
only if there is an interval `[a, b]` such that `𝓗^j(E ⊗^L Lf^*M) = 0` for every `j ∉ [a, b]` and
every quasi-coherent `𝒪_X`-module `M`.

Source statement: "Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated
algebraic spaces. We claim that any $E\in D_{\operatorname{qc}}(Y)$ is $f$-perfect if, and only if,
there exists $[a,b]\subseteq \mathbb{Z}$ such that $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L}
f^\ast M)\cong 0$ for all $j\not\in [a,b]$ and $M\in \operatorname{Qcoh}(X)$."

`M` is placed in degree `0`.  It holds for any morphism `f` of algebraic spaces: neither direction
of the argument uses that `X` and `Y` are quasi-compact and quasi-separated, so the printed
statement is the special case of a morphism of quasi-compact quasi-separated algebraic spaces. -/
@[paper GL26 "rmk:relative_perfects3"]
theorem isRelativelyPerfect_iff_exists_bounds (f : Y ⟶ X) {E : D B S hS Y} (hE : Dqc Y E) :
    IsRelativelyPerfect f E ↔ ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M →
      ∀ j ∉ Set.Icc a b,
        IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
          (tensorObj E ((pull f).obj
            ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M)))) := by
  let : ((tensor Y).obj E).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS Y).commShift_right E
  have : ((tensor Y).obj E).IsTriangulated :=
    (smallEtaleDerivedTensorProduct B S hS Y).exact_right E
  have : (pull f).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS f
  exact isRelativelyPerfect_iff.trans <| (and_iff_right hE).trans
    (DerivedCategory.forall_derivedCategoryBBounded_map_obj_iff
    (pull f ⋙ (tensor Y).obj E) (isWeakSerre_isQuasicoherentOnSite X)
    (isWeakSerre_isQuasicoherentOnSite Y)
    (isClosedUnderColimitsOfShape_quasicoherentSheaves_schemeUniverse B S hS X.1 X.2 _)
    fun M hM ↦ qcohDerived_smallEtaleDerivedTensor Y E _ hE
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f _
        (dbqc_singleFunctor_obj hM 0).2))

end DCAG.RelativelyPerfect
