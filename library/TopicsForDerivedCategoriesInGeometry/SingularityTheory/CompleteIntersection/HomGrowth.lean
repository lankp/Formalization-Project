/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Quotients.AlgebraicQuotient
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceExistence
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteDatumSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PullbackComparison
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.SingleMorphismHomDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupRelativeProj
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjProper
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.RestrictionComparison
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.EquivalenceRelationGroupoid
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Quotients.ChartRelation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SubalgebraChartSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportFlatPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafChartCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafRingSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionIdChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.FiniteLocallyFreeBiproduct
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import Preliminaries.CommutativeAlgebra.PolynomialGrowth.RealConstants
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseRingAddEquiv
public import Preliminaries.ModulesOnSites.HalveGradedModule
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.SymmetricAlgebraGrowth
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChangeCompAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeComposition
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCoveringFpqc
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.BigSitePullbackSquare
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MorphismsOfSchemes.Affine.RelativeSpecCriterion
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.Schemes.PullbackSections.Stalk
public import SchemeTheory.Varieties.TwistedSheaf.Dimension
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HomDimensionBound
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtFiniteType
public import TriangulatedCategories.Linear.ExtGrowth

/-!
# Polynomial growth of the extensions of a complex supported at complete intersection points

Let $X$ be a proper scheme over a field $k$ and $E, F \in D^b_{\mathrm{coh}}(X)$.  If the local ring
of $X$ at every closed point of $\operatorname{Supp}(E)$ is a complete intersection, then the
dimensions of $\operatorname{Hom}(E, F[n])$, $n \ge 0$, have polynomial growth.

## Main results

* `DCAG.CompleteIntersection.exists_isBigO_finrank_cohomologyOverField_sheafExt`: the
  dimensions of $H^p(X, \mathcal{E}xt^{2m + e}(E, F))$ are $O(m^N)$, for one $N$.
* `DCAG.CompleteIntersection.hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk`: the
  dimension of `Hom(E, F[n])` grows polynomially if the local rings at the closed points of the
  support of `E` are complete intersections ([Lan26l, Theorem 5.5]).

## References

* [Lan26l], Theorem 5.5 (`thm:global_growth`)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Filter Asymptotics

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (E F : DerivedCategory X.Modules)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)
  (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f
    ∀ x ∈ Scheme.Modules.derivedSupp E, IsClosed {x} →
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x))

include hE hF h in
/-- Let $X$ be a proper scheme over a field $k$ and $E, F \in D^b_{\mathrm{coh}}(X)$, such that
$\mathcal{O}_{X,x}$ is a complete intersection for every closed point $x$ of
$\operatorname{Supp}(E)$.  There is an integer $N$ such that $\dim_k H^p(X, \mathcal{E}xt^{2m +
e}(E, F)) = O(m^N)$ for all $p$ and $e$.  The sheaves $\mathcal{E}xt^{2m + e}(E, F)$, $m \in
\mathbb{Z}$, form a graded module of finite type over
$\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$, with $\mathcal{V}$ in degree one. -/
theorem exists_isBigO_finrank_cohomologyOverField_sheafExt :
    ∃ N : ℕ, ∀ (p : ℕ) (e : ℤ),
      (fun m : ℕ ↦ (Module.finrank k
        (cohomologyOverField k f (sheafExtModule E F (2 * m + e)) p) : ℝ)) =O[atTop]
          fun m : ℕ ↦ (m : ℝ) ^ N := by
  have := isCoherent_hochschildSheaf f
  have : (hochschildSheaf f).IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent _
  have : (hochschildSheaf f).IsFiniteType :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).2
  obtain ⟨N, hN⟩ :=
    exists_isBigO_finrank_cohomologyOverField_piece_symmetricAlgebra k f (hochschildSheaf f)
  have := isFiniteType_sheafExtGradedModule f E F hE hF h
  refine ⟨N, fun p e ↦ ?_⟩
  have (n : ℤ) : (((sheafExtGradedModule f E F hE hF).halve e).piece n).IsQuasicoherent := by
    rw [SheafOfModules.GradedModule.halve_piece]
    exact isQuasicoherent_sheafExtGradedModule_piece f E F hE hF (2 * n + e)
  have := (sheafExtGradedModule f E F hE hF).isFiniteType_halve e
  exact (hN ((sheafExtGradedModule f E F hE hF).halve e) p).congr_left fun m ↦
    congrArg (fun M ↦ (Module.finrank k (cohomologyOverField k f M p) : ℝ))
      ((SheafOfModules.GradedModule.halve_piece _ e m).trans
        (sheafExtGradedModule_piece f E F hE hF (2 * m + e)))

include hE hF h in
/-- **Theorem 5.5** (`thm:global_growth`).  Let $X$ be a proper scheme over a field $k$ and $E, F
\in D^b_{\mathrm{coh}}(X)$.  Suppose that $\mathcal{O}_{X,x}$ is a complete intersection for every
closed point $x$ of $\operatorname{Supp}(E)$.  Then the vector spaces $\operatorname{Hom}(E, F[n])$,
$n \ge 0$, are finite-dimensional and their dimensions have polynomial growth.

Source statement: Let $X$ be a proper scheme over $k$. Choose $E,F\in D^b_{\operatorname{coh}}(X)$.
Suppose that $\mathcal{O}_{X,x}$ is a complete intersection for every closed point $x$ of
$\operatorname{Supp}(E)$. Then $\{\dim_k\operatorname{Hom}(E,F[n])\}_{n\geq 0}$ has polynomial
growth. -/
@[paper Lan26l "thm:global_growth"]
theorem hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk :
    letI := modulesLinearOverField k f
    HasPolynomialExtGrowth k E F := by
  let _ := modulesLinearOverField k f
  obtain ⟨d, hd⟩ := exists_natCast_le_of_ne_top (topologicalKrullDim_ne_top_of_isProper k f)
  obtain ⟨N, hN⟩ := exists_isBigO_finrank_cohomologyOverField_sheafExt k f E F hE hF h
  exact (hasPolynomialExtGrowth_iff_hasPolynomialGrowth_finrank k E F).2
    ⟨fun n ↦ finite_hom_shift E F k f hE hF n,
      HasPolynomialGrowth.of_isBigO_even_odd _
        (fun p q ↦ Module.finrank k (cohomologyOverField k f (sheafExtModule E F q) p)) d N
        (fun p _ e _ ↦ hN p e)
        (Eventually.of_forall fun n ↦ finrank_hom_shift_le_sum E F k f hE hF d hd n)⟩

end DCAG.CompleteIntersection
