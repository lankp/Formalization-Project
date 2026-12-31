/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorShift
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.CommShiftTwoRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MonoidalClosed
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import Preliminaries.Tags.Attribute

/-!
# Lemma 2.13: `D_qc(X)` is a closed `Δ`-category

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`): "For each `X ∈ Sp`, set
`X^* = X_* = D_qc(X)`, which is a closed `Δ`-category with product `⊗` and internal Hom
`𝐑𝓗om(E, -)`."

In Lipman, *Notes on derived functors and Grothendieck duality*, (3.6.7)(c), a *monoidal
`Δ`-category* is a `Δ`-category (a triangulated category) that is a symmetric monoidal category
whose product `⊗` is a `Δ`-functor of two variables in the sense of (2.4.3): `⊗(-, B)` and
`⊗(A, -)` are `Δ`-functors, with isomorphisms `θ₁ : TA ⊗ B ≅ T(A ⊗ B)` and
`θ₂ : A ⊗ TB ≅ T(A ⊗ B)`, natural in the other variable, such that the two composites
`TA ⊗ TB ⟶ TT(A ⊗ B)` (`θ₁` then `θ₂`, and `θ₂` then `θ₁`) are negatives of each other.  It is
*closed* when `- ⊗ B` has a right adjoint `[B, -]` (Definition 3.5.1).  No compatibility of the
associativity, unit and symmetry isomorphisms, or of the internal Hom, with `T` is required.

## Main results

* `closedDeltaCategory_dqc`: **Lemma 2.13**, "closed `Δ`-category": for `X ∈ Sp`, `D_qc(X)` is a
  triangulated category (Stacks 06UQ), symmetric monoidal with product `⊗^L` (`symmetricDqc`),
  whose product is a `Δ`-functor of two variables (`tensorQcCommShift₂`, with `⊗(A, -)` and
  `⊗(-, B)` triangulated), and closed (`monoidalClosedDqcOfQcqs`, internal Hom `𝐑𝓗om(E, -)` of
  Lemma 2.11).
* `isTriangulated_of_tensorQcRight_adjunction`: the internal Hom is exact.

The rest of Lemma 2.13 (the adjoint pair `(^*, _*)` of monoidal `Δ`-pseudofunctors of Lipman
(3.6.10)) is `Mates.dqcPullPushData`
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Qcqs.lean`),
the results of
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/DeltaQc.lean` on
the shifts and `dqcPullPushData_isMonoidal`
(`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/MonoidalPseudofunctor.lean`).

## Implementation notes

### Formal statements

Mathlib's `Functor.CommShift₂Int` gives the commutation isomorphisms with the shift by every
`n ∈ ℤ` in each variable, natural in the other variable, which for two shifts `p`, `q` commute up
to the sign `(-1) ^ (p * q)`; for `p = q = 1` this is the anticommutation of Lipman (2.4.3).  A
`Δ`-functor is a functor commuting with the shifts (Mathlib's `Functor.CommShift`, determined by
the shift by `1`) and triangulated (`Functor.IsTriangulated`).

The definitions used are in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal/Defs.lean`:

* `tensorCommShift₂`: `⊗^L` on `D(𝒪_X)` is a `Δ`-functor of two variables (Mathlib's
  `Functor.CommShift₂Int`): AxiomMath's `DerivedTensorProduct.commShift₂` (Stacks 06YU);
* `tensorQcCommShift₂`: the same for the product of the monoidal category `D_qc(X)`, restricted
  along the inclusion (`Functor.CommShift₂.ofPostcompInt`).

The proofs use AxiomMath's `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor` (Stacks
08F5), `AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory` (Stacks 06UQ),
`AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived` (Stacks 0CR4, the coherator of Lemma 2.11).

### Non-vacuity

The structures exist for every quasi-compact quasi-separated algebraic space.

## References

* [GL26] Lemma 2.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06UQ, 06YU, 08F5, 0CR4, 0FPT.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace

open DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D(𝒪_X)` -/

section D

variable (X : AlgebraicSpaces B S hS)

/-- The shift structure of `M ⊗^L -` read off `tensorCommShift₂` is that of
`RelativelyQuasiPerfect.instCommShiftTensorObj`. -/
theorem tensorCommShift₂_commShiftObj (M : D B S hS X) :
    (tensorCommShift₂ X).commShiftObj M = instCommShiftTensorObj M :=
  rfl

/-- The shift structure of `- ⊗^L E` read off `tensorCommShift₂` is that of
`RelativelyQuasiPerfect.instCommShiftTensorFlipObj`. -/
theorem tensorCommShift₂_commShiftFlipObj (E : D B S hS X) :
    (tensorCommShift₂ X).commShiftFlipObj E = instCommShiftTensorFlipObj E :=
  rfl

end D

/-! ### `D_qc(X)` -/

section Dqc

variable {X : AlgebraicSpaces B S hS}

/-- The shift structure of `A ⊗^L -` on `D_qc(X)` read off `tensorQcCommShift₂` is that of
`RelativelyQuasiPerfect.instCommShiftTensorQc`. -/
theorem tensorQcCommShift₂_commShiftObj (A : (Dqc X).FullSubcategory) :
    (tensorQcCommShift₂).commShiftObj A = instCommShiftTensorQc A :=
  rfl

/-- The shift structure of `- ⊗^L B` on `D_qc(X)` read off `tensorQcCommShift₂` is that of
`RelativelyQuasiPerfect.instCommShiftTensorQcRight`. -/
theorem tensorQcCommShift₂_commShiftFlipObj (B' : (Dqc X).FullSubcategory) :
    (tensorQcCommShift₂).commShiftFlipObj B' = instCommShiftTensorQcRight B' :=
  rfl

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the internal Hom of `D_qc(X)` is exact: every
right adjoint `H` of `- ⊗^L E` on `D_qc(X)`, in particular `𝐑𝓗om(E, -)`
(`tensorQcRightQcHomAdj`), is a triangulated functor for the commutation with the shifts that the
adjunction gives.  This is Mathlib's `Adjunction.isTriangulated_rightAdjoint`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(Δ, internal Hom)"]
theorem isTriangulated_of_tensorQcRight_adjunction {E : (Dqc X).FullSubcategory}
    {H : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj : tensorQcRight E ⊣ H) :
    letI := adj.rightAdjointCommShift ℤ
    H.IsTriangulated :=
  letI := adj.rightAdjointCommShift ℤ
  haveI := adj.commShift_of_leftAdjoint ℤ
  adj.isTriangulated_rightAdjoint

end Dqc

/-! ### Lemma 2.13, "closed `Δ`-category" -/

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), "closed `Δ`-category": for a quasi-compact
quasi-separated algebraic space `X` (`X ∈ Sp`), `D_qc(X)` is a closed `Δ`-category in the sense of
Lipman (3.6.7)(c) and Definition 3.5.1, with product `⊗^L` and internal Hom `𝐑𝓗om(E, -)`:
* it is a triangulated category (Stacks 06UQ, the instance `Dqc_isTriangulated`);
* it is symmetric monoidal with product `⊗^L` (`monoidalDqc`, `symmetricDqc`; Stacks 0FPT, 08F5);
* `⊗^L` is a `Δ`-functor of two variables (Lipman (2.4.3)): it commutes with the shifts in both
  variables with the sign `(-1) ^ (p * q)` (`tensorQcCommShift₂`), and `A ⊗^L -` and `- ⊗^L B`
  are triangulated;
* it is closed: `- ⊗^L E` has the right adjoint `𝐑𝓗om(E, -)` of Lemma 2.11
  (`monoidalClosedDqcOfQcqs`).

Source statement: Let $\operatorname{Sp}$ be the category of quasi-compact quasi-separated algebraic
spaces over a base scheme (e.g.\ $\mathbb{Z}$). For each $X\in \operatorname{Sp}$, set $X^\ast =
X_\ast = D_{\operatorname{qc}}(X)$, which is a closed $\Delta$-category with product $\otimes$ and
internal Hom $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,-)$. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(closed Δ-category)"]
theorem closedDeltaCategory_dqc (X : Sp B S hS) :
    letI := monoidalDqc X.obj
    letI := tensorQcCommShift₂ (X := X.obj)
    Nonempty (SymmetricCategory (Dqc X.obj).FullSubcategory) ∧
      (∀ A, ((curriedTensor (Dqc X.obj).FullSubcategory).obj A).IsTriangulated) ∧
      (∀ B', ((curriedTensor (Dqc X.obj).FullSubcategory).flip.obj B').IsTriangulated) ∧
      Nonempty (MonoidalClosed (Dqc X.obj).FullSubcategory) :=
  ⟨⟨symmetricDqc X.obj⟩, fun A ↦ tensorQc_isTriangulated A,
    fun B' ↦ tensorQcRight_isTriangulated B',
    ⟨monoidalClosedDqcOfQcqs X.obj X.property.isQuasiCompactSpace
      X.property.isQuasiSeparatedSpace⟩⟩

end DCAG.Mates
