/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedCoherator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOfIsIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisGlueing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineQuasiCoherent
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel

/-!
# The coherator `DQ_X` of a quasi-compact quasi-separated algebraic space

Let `X` be a quasi-compact and quasi-separated algebraic space over a scheme `S`. Stacks 0CR4 says
that the inclusion `D_QCoh(𝒪_X) ⥤ D(𝒪_X)` has a right adjoint `DQ_X`.

## Main results

* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isOpenSubspace`: an open subspace of an
  absolutely quasi-separated algebraic space is absolutely quasi-separated.

## References

* [Stacks Project, Tag 0CR4](https://stacks.math.columbia.edu/tag/0CR4)
* [Stacks Project, Tag 0CQS](https://stacks.math.columbia.edu/tag/0CQS)
* [Stacks Project, Tag 0CQR](https://stacks.math.columbia.edu/tag/0CQR)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08F4](https://stacks.math.columbia.edu/tag/08F4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.ObjectProperty
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

universe w u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance] enoughInjectives_modules
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- An open subspace of an absolutely quasi-separated algebraic space is absolutely
quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_of_isOpenSubspace
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hFqs : IsAbsolutelyQuasiSeparated B S hS F)
    (U : Subfunctor F) (hU : IsOpenSubspace B S hS U) :
    IsAbsolutelyQuasiSeparated B S hS U.toFunctor := by
  have hmono : Mono U.ι := inferInstance
  have hqsmor : IsQuasiSeparated B S hS U.ι := by
    intro Z hZalg hZqc g
    have hdiag : IsIso (pullback.diagonal U.ι) :=
      (pullback.isIso_diagonal_iff U.ι).2 hmono
    let : IsIso (pullback.diagonal U.ι) := hdiag
    have hfst : IsIso (pullback.fst g (pullback.diagonal U.ι)) := by infer_instance
    exact IsQuasiCompactSpace.of_iso B S hS hZqc
      (asIso (pullback.fst g (pullback.diagonal U.ι))).symm
  exact isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hU.1 hFqs hqsmor

end AlgebraicGeometry.Space

end
