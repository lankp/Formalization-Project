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
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.EquivalenceCriterion
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Lift

/-!
# Direct images with fibres of dimension at most two are localizations

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y`, all of
whose fibres have dimension at most two.  For a closed subset `Z ⊆ |X|`, the direct image identifies
`D^b_{coh,Z}(X)` with the Verdier quotient of `D^b_{coh,|f|⁻¹(Z)}(Y)` by the kernel of `Rf_*`.

## Main results

* `DCAG.DirectImageLocalization.isEquivalence_quotientPush`: the functor `Φ^Z_f` is an
  equivalence.

## References

* [Lan26m] P. Lank, Theorem A.5 (= Theorem 1.4).

## Tags

derived direct image, Verdier quotient, localization, proper morphism
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- Let `P ⟶ Q ⟶ C ⟶ P⟦1⟧` be a distinguished triangle whose third object lies in `D^{≤ a - 2}`.
Then every morphism from `P` to an object of `D^{≥ a}` factors through `P ⟶ Q`. -/
private theorem exists_fac_of_isLE_of_isGE {P Q C A : D B S hS Y} {q : P ⟶ Q} {p : Q ⟶ C}
    {d : C ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk q p d ∈ distTriang _) {a : ℤ} (hC : C.IsLE (a - 2))
    (hA : A.IsGE a) (g : P ⟶ A) : ∃ σ : Q ⟶ A, q ≫ σ = g := by
  have hC' : (C⟦(-1 : ℤ)⟧).IsLE (a - 1) :=
    DerivedCategory.TStructure.t.isLE_shift C (a - 2) (-1) (a - 1) (by lia)
  obtain ⟨σ, hσ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) g
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ (a - 1) a (by lia) hC' hA)
  exact ⟨σ, hσ.symm⟩

/-- **Theorem A.5** (`thm:cd2-localization`), which is **Theorem 1.4** (`thm:intro-cd2`): let
`f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y`, all of whose
fibres over the points of `X` have dimension at most two.  Then the functor
`Φ^Z_f : D^b_{coh,|f|⁻¹(Z)}(Y)/ker(Rf_*) ⥤ D^b_{coh,Z}(X)` is an equivalence for every closed subset
`Z` of `|X|`.

Source statement: "Assume [Setup A.1].  Suppose that
$\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$.  Then $\Phi^Z_f$ is
an equivalence for every closed subset $Z \subseteq |X|$."

Setup A.1 reads "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces such that
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$."  That `Y` is Noetherian follows from the
other hypotheses and is not assumed. -/
@[paper Lan26m "thm:cd2-localization", paper Lan26m "thm:intro-cd2"]
theorem isEquivalence_quotientPush (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)}
    (hZ : IsClosed Z) : (quotientPush f hX hf hZ).IsEquivalence := by
  refine isEquivalence_quotientPush_of_exists_hom hX hf h hZ fun N hN a ↦ ?_
  obtain ⟨Q, C, q, p, d, hQ, hq, hT, hC⟩ := exists_hom_isIso_push_map hX hf h h2 hZ hN (a - 2)
  exact ⟨Q, hQ, q, hq, fun A hA g ↦ exists_fac_of_isLE_of_isGE hT hC hA g⟩

end DCAG.DirectImageLocalization
