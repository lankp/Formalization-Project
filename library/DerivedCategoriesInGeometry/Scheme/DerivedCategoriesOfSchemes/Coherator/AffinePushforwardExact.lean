/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/Coherator/AffinePushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Std.Tactic.BVDecide.Normalize.Prop
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic

/-!
# Exactness of the direct image along an affine morphism on quasi-coherent modules

The direct image along an affine morphism of schemes is an exact functor on quasi-coherent modules,
since the higher direct images of quasi-coherent modules vanish [Stacks, Tag 01XC].

## Main results

* `AlgebraicGeometry.affinePushforwardPreservesFiniteLimits`,
  `AlgebraicGeometry.affinePushforwardPreservesFiniteColimits`: the direct image on quasi-coherent
  modules is exact.

## References

* [Stacks Project, Tag 08D7](https://stacks.math.columbia.edu/tag/08D7)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AlgebraicGeometry

universe u

/-- The direct image along an affine morphism preserves finite limits of quasi-coherent modules. -/
@[stacks 08D7 "exactness, kernels"]
instance affinePushforwardPreservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] : PreservesFiniteLimits (quasicoherentPushforward f) := by
  have : PreservesFiniteLimits
      (quasicoherentPushforward f ⋙ (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι) :=
    @comp_preservesFiniteLimits _ _ _ _ _ _
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι (Scheme.Modules.pushforward f)
      inferInstance (DCAG.SchemeCohomology.pushforward_preservesFiniteLimits f)
  exact preservesFiniteLimits_of_reflects_of_preserves (quasicoherentPushforward f)
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι

/-- The direct image along an affine morphism preserves short exact sequences of quasi-coherent
modules. -/
private theorem shortExact_map_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [(Scheme.Modules.pushforward f).Additive] (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : S.X₁.IsQuasicoherent) (h₃ : S.X₃.IsQuasicoherent) :
    (S.map (Scheme.Modules.pushforward f)).ShortExact := by
  let : HasDerivedCategory X.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory Y.Modules := HasDerivedCategory.standard _
  have : PreservesFiniteLimits (Scheme.Modules.pushforward f) :=
    DCAG.SchemeCohomology.pushforward_preservesFiniteLimits f
  exact ((Functor.rightAcyclic_and_shortExact_map_of_shortExact _ S hS).1
    (DCAG.Cohomology.AffineComparison.rightAcyclic_pushforward_of_isAffineHom f S.X₁)
    (DCAG.Cohomology.AffineComparison.rightAcyclic_pushforward_of_isAffineHom f S.X₃)).2

/-- The direct image along an affine morphism preserves finite colimits of quasi-coherent modules.
-/
@[stacks 08D7 "exactness, cokernels"]
instance affinePushforwardPreservesFiniteColimits {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] : PreservesFiniteColimits (quasicoherentPushforward f) := by
  let P : ObjectProperty X.Modules := SheafOfModules.isQuasicoherent X.ringCatSheaf
  let Q : ObjectProperty Y.Modules := SheafOfModules.isQuasicoherent Y.ringCatSheaf
  let : Abelian P.FullSubcategory := instAbelianQuasicoherentModules X
  let : Abelian Q.FullSubcategory := instAbelianQuasicoherentModules Y
  let : Preadditive P.FullSubcategory := Abelian.toPreadditive
  let : Preadditive Q.FullSubcategory := Abelian.toPreadditive
  let F : P.FullSubcategory ⥤ Q.FullSubcategory := quasicoherentPushforward f
  let I : P.FullSubcategory ⥤ X.Modules := P.ι
  let J : Q.FullSubcategory ⥤ Y.Modules := Q.ι
  have : PreservesFiniteLimits I :=
    DCAG.AlgebraicGeometry.QuasicoherentDerived.isQuasicoherent_ι_preservesFiniteLimits X
  have : PreservesFiniteColimits I :=
    DCAG.AlgebraicGeometry.QuasicoherentDerived.isQuasicoherent_ι_preservesFiniteColimits X
  have : PreservesFiniteLimits J :=
    DCAG.AlgebraicGeometry.QuasicoherentDerived.isQuasicoherent_ι_preservesFiniteLimits Y
  have : PreservesFiniteColimits J :=
    DCAG.AlgebraicGeometry.QuasicoherentDerived.isQuasicoherent_ι_preservesFiniteColimits Y
  have : PreservesFiniteLimits F := affinePushforwardPreservesFiniteLimits f
  have : F.Additive := F.additive_of_preserves_binary_products
  have : I.Additive := I.additive_of_preserves_binary_products
  have : J.Additive := J.additive_of_preserves_binary_products
  have : (Scheme.Modules.pushforward f).Additive :=
    Functor.additive_of_preserves_binary_products _
  have hF := ((Functor.exact_tfae F).out 1 4).mp fun (S : ShortComplex P.FullSubcategory) hS ↦
    CategoryTheory.ShortExact.reflects_shortExact_of_faithful J
      (show ((S.map F).map J).ShortExact from shortExact_map_pushforward f (S.map I)
        (ShortComplex.ShortExact.map_of_exact hS I) S.X₁.property S.X₃.property)
  exact hF.2

end AlgebraicGeometry

end
