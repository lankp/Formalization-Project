/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/Coherator/AffineDerivedPushforwardAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Std.Tactic.BVDecide.Normalize.Prop
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic

/-!
# The derived direct image of a complex of quasi-coherent modules along an affine morphism

Let `f` be an affine morphism of schemes and `K` a complex of quasi-coherent modules. Then
`f_* K ⟶ Rf_* K` is an isomorphism, since the terms of `K` are acyclic for `f_*` [Stacks, Tag 0G9N].

## Main results

* `AlgebraicGeometry.affineRightDerivedPushforward_unit_isIso`: the statement for every right
  derived functor of `f_*`.

## References

* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

universe u

/-- Let `f` be an affine morphism of schemes and `K` a complex of quasi-coherent modules. Then the
canonical map `f_* K ⟶ Rf_* K` is an isomorphism. -/
theorem affineRightDerivedPushforward_unit_isIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (RF : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules)
    (α : (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]
    (K : CochainComplex X.Modules ℤ)
    (hK : ∀ n, (K.X n).IsQuasicoherent) :
    IsIso (α.app ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)) :=
  isIso_to_rightDerived_of_termwise_acyclic f K hK
    (fun n ↦
      DCAG.Cohomology.AffineComparison.rightAcyclic_pushforward_of_isAffineHom f (K.X n)) RF α

end AlgebraicGeometry

end
