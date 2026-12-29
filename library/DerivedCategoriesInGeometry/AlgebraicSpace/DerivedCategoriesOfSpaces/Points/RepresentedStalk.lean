/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Modules.RepresentedAssociatedModuleRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSup
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.CohenMacaulayDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkHomology
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Varieties.FiberRank.GenericPoint

/-!
# The cohomology at a point of a complex on a scheme

Let `U` be a scheme and `h_U` the algebraic space it represents.  For a complex `ω` on `U` with
quasi-coherent cohomology and the associated complex `K` on `h_U`, the cohomology of `K` at a
point `u` is zero exactly when the stalk of the cohomology of `ω` is.  A dualizing complex has full
support.

## Main results

* `DCAG.AlgebraicSpace.isZero_cohomologyStalk_iff_subsingleton_stalk`: the cohomology of `K`
  at `u` is zero if and only if the stalk at `u` of the cohomology of `ω` is.
* `DCAG.AlgebraicSpace.isZero_cohomologyStalk_iff_derivedStalk`: the same with the
  cohomology of the complex of stalks at `u`.
* `DCAG.AlgebraicSpace.supp_eq_univ_of_isDualizingOnRepresented`: the support of a
  dualizing complex is everything.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 2.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0A7G.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace


universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Stalk

variable {U : BigFppfOver B S hS} {K : D B S hS (yonedaSpace B S hS U)}
  {ω : DerivedCategory ((BigFppfOver.toScheme B S hS).obj U).Modules}
  (e : K ≅ (representedDerivedAssociatedModule B S hS U).obj ω)
  (hω : ∀ i, ((DerivedCategory.homologyFunctor _ i).obj ω).IsQuasicoherent)

include e hω

/-- **The cohomology at a point of a complex on a scheme.**  Let `U` be a scheme, `ω` an object of
$D(\mathcal{O}_U)$ with quasi-coherent cohomology and `K` the associated object on the algebraic
space `h_U`.  Then $\mathcal{H}^i(K)_u$ is zero if and only if $\mathcal{H}^i(\omega)_u$ is. -/
theorem isZero_cohomologyStalk_iff_subsingleton_stalk (i : ℤ)
    (u : (BigFppfOver.toScheme B S hS).obj U) :
    IsZero (cohomologyStalk K i u) ↔
      Subsingleton (((DerivedCategory.homologyFunctor _ i).obj ω).presheaf.stalk u) := by
  let F := (DerivedCategory.homologyFunctor _ i).obj ω
  let i₁ : (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS _ _) i).obj K ≅
      (representedAssociatedModule B S hS U (isAlgebraicSpace_yoneda B S hS U)).obj F :=
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
      ((representedAssociatedModule B S hS U
        (isAlgebraicSpace_yoneda B S hS U)).mapDerivedCategoryHomologyIso i).app ω
  let i₂ := representedZariskiRestrictionIso B S hS U (isAlgebraicSpace_yoneda B S hS U) i₁ ≪≫
    representedZariskiRestrictionAssociatedModuleIso B S hS U F (hω i)
  have h : Subsingleton ((DCAG.Duality.modulesStalkFunctor u).obj
        (representedZariskiRestriction B S hS U _
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS _ _) i).obj K))) ↔
      Subsingleton ((DCAG.Duality.modulesStalkFunctor u).obj F) :=
    ModuleCat.isZero_iff_subsingleton.symm.trans
      ((((DCAG.Duality.modulesStalkFunctor u).mapIso i₂).isZero_iff).trans
        ModuleCat.isZero_iff_subsingleton)
  exact AddCommGrpCat.isZero_iff_subsingleton.trans h

/-- Let `U` be a scheme, `ω` an object of $D(\mathcal{O}_U)$ with quasi-coherent cohomology, `K` the
associated object on the algebraic space `h_U`, and `E` a complex which represents `ω`.  Then
$\mathcal{H}^i(K)_u$ is zero if and only if the `i`-th cohomology of the complex of stalks $E_u$ is
zero. -/
theorem isZero_cohomologyStalk_iff_derivedStalk
    (E : CochainComplex ((BigFppfOver.toScheme B S hS).obj U).Modules ℤ)
    (eE : DerivedCategory.Q.obj E ≅ ω) (i : ℤ) (u : (BigFppfOver.toScheme B S hS).obj U) :
    IsZero (cohomologyStalk K i u) ↔
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        (DCAG.Duality.derivedStalkOfComplex u E)) :=
  (isZero_cohomologyStalk_iff_subsingleton_stalk e hω i u).trans
    (ModuleCat.isZero_iff_subsingleton.symm.trans
      (DCAG.Duality.stalkHomologyIso u E eE i).isZero_iff)

end Stalk

/-- The support of a dualizing complex on a locally Noetherian scheme `U`, as an object of
$D(\mathcal{O})$ of the algebraic space `h_U`, is everything.  The stalk of a dualizing complex at a
point is not zero by AxiomMath's
`DCAG.Duality.exists_nontrivial_stalk_homology_of_isDualizingComplex`. -/
theorem supp_eq_univ_of_isDualizingOnRepresented {U : BigFppfOver B S hS}
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    {K : D B S hS (yonedaSpace B S hS U)} (hK : Dqc _ K)
    (h : IsDualizingOnRepresented B S hS U K) : supp _ K = Set.univ := by
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  refine Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨u, rfl⟩ := (pointsEquivScheme B S hS U).symm.surjective p
  obtain ⟨i, hi⟩ := DCAG.Duality.exists_nontrivial_stalk_homology_of_isDualizingComplex hω u
  refine (mem_supp_iff_nonempty_cohomologyDegrees K _).2 ⟨i, not_not.1 fun hn ↦
    not_subsingleton_iff_nontrivial.2 hi ?_⟩
  exact (isZero_cohomologyStalk_iff_subsingleton_stalk e
    (DCAG.Duality.isQuasicoherent_homology_of_isDualizingComplex hω) i u).1
      ((isZero_cohomologyStalk_iff hK i u).2 hn)

end DCAG.AlgebraicSpace
