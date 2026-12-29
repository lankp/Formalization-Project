/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineSpaceQuasicoherentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicRepresentableComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.PushforwardInjectiveAcyclicity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective

/-!
# Cohomology of quasi-coherent modules on an affine algebraic space, and along affine morphisms

Let `S` be a scheme contained in a big fppf site `B`. Cohomology of an `𝒪_X`-module on an
algebraic space `X` over `S` is the right derived functor of global sections on the small étale
ringed site of `X`, at the module universe of the structure rings.

* `H^p(W, 𝓙) = 0` for `p > 0`, for a quasi-coherent `𝒪_W`-module `𝓙` on an affine algebraic
  space `W`: the representing affine scheme, read as an étale chart, is a final object of the
  small étale site, so global sections are the sections over it, whose higher derived functors
  vanish on quasi-coherent modules
  (`AlgebraicGeometry.Space.isZero_rightDerived_evaluation_of_isAffineChart`).
* For a morphism `g : W ⟶ X`, the derived functors of `Γ(X, g_* −)` and of `Γ(W, −)` vanish at
  the same modules: `Γ(X, g_* −)` is `Γ(W, −)` with scalars restricted
  (`DCAG.Cohomology.SiteModules.globalSectionsPushforwardIso`, for the morphism of small étale
  ringed topoi of Stacks 03G8 and its inverse image).
* Hence, for an affine morphism `g : W ⟶ X` from an affine algebraic space and a quasi-coherent
  `𝓙` on `W`, `H^p(X, g_*𝓙) = 0` for `p > 0`: the collapse of Stacks 0D2U
  (`AlgebraicGeometry.Space.cohomologyCollapseIsoOfIsAffineHomOfIsQuasicoherent`) identifies it
  with the `p`-th derived functor of `Γ(X, g_* −)` at `𝓙`.

## Main results

* `AlgebraicGeometry.Space.isZero_rightDerived_globalSections_of_isAffineSpace`
* `AlgebraicGeometry.Space.isZero_rightDerived_comp_modulePushforward_iff`
* `AlgebraicGeometry.Space.isZero_rightDerived_globalSections_modulePushforward_of_isAffineHom`

## References

* [Stacks Project, Tag 0D2U](https://stacks.math.columbia.edu/tag/0D2U)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 0733](https://stacks.math.columbia.edu/tag/0733)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Global sections along a direct image -/

variable {B S hS}

/-- Restricting scalars after an additive functor does not change where its right derived
functors vanish: restriction of scalars is exact and does not change the underlying group. -/
theorem isZero_rightDerived_comp_restrictScalars_iff {A : Type*} [Category* A] [Abelian A]
    [HasInjectiveResolutions A] {R R' : Type*} [Ring R] [Ring R'] (F : A ⥤ ModuleCat.{v} R)
    (hF : F.Additive) (φ : R' →+* R) (p : ℕ) (M : A) :
    IsZero (((F ⋙ ModuleCat.restrictScalars.{v} φ).rightDerived p).obj M) ↔
      IsZero ((F.rightDerived p).obj M) := by
  have := hF
  have : (ModuleCat.restrictScalars.{v} φ).PreservesHomology :=
    ((Functor.exact_tfae (ModuleCat.restrictScalars.{v} φ)).out 2 3).mp fun T hT ↦ by
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢; assumption
  rw [((Functor.rightDerivedCompIso F (ModuleCat.restrictScalars.{v} φ) p).app M).isZero_iff,
    ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

/-- **Global sections are unchanged by a direct image, at the level of derived functors.**  For
a morphism `g : W ⟶ X` of algebraic spaces and an `𝒪_W`-module `𝓜`, the `p`-th derived functor
of `Γ(X, g_* −)` vanishes at `𝓜` exactly when `H^p(W, 𝓜)` does.

`Γ(X, g_* −)` is `Γ(W, −)` followed by restriction of scalars along `Γ(X, 𝒪_X) ⟶ Γ(W, 𝒪_W)`
(`DCAG.Cohomology.SiteModules.globalSectionsPushforwardIso`, transported along
`AlgebraicGeometry.Space.modulePushforwardIso`), and restriction of scalars is exact and does
not change the underlying group. -/
theorem isZero_rightDerived_comp_modulePushforward_iff {W X : AlgebraicSpaces B S hS}
    (g : W ⟶ X) (M : Modules.{u, u} B S hS W.1 W.2) (p : ℕ) :
    have := hasInjectiveResolutions_modules B S hS W.1 W.2
    (IsZero (((modulePushforward B S hS g ⋙ globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O))).rightDerived p).obj M) ↔
      IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS W.1 W.2).O))).rightDerived p).obj M)) := by
  have := hasInjectiveResolutions_modules B S hS W.1 W.2
  have e := Functor.isoWhiskerRight (modulePushforwardIso B S hS g).symm
      (globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) ≪≫
    globalSectionsPushforwardIso (smallEtaleRingedToposModulesHom B S hS g)
  have := Functor.additive_of_iso e
  have e' := (Functor.rightDerivedIsoOfNatIso e p).app M
  exact e'.isZero_iff.trans (isZero_rightDerived_comp_restrictScalars_iff _
    (globalSectionsFunctor_additive _) _ p M)

/-- **The higher cohomology of the direct image of a quasi-coherent module along an affine
morphism from an affine algebraic space vanishes.**  Let `g : W ⟶ X` be an affine morphism of
algebraic spaces over `S` with `W` affine, and `𝓙` a quasi-coherent `𝒪_W`-module.  Then
`H^p(X, g_*𝓙) = 0` for `p > 0`.

The collapse of Stacks 0D2U identifies `H^p(X, g_*𝓙)` with the `p`-th derived functor of
`Γ(X, g_* −)` at `𝓙`, which vanishes with `H^p(W, 𝓙)` by
`AlgebraicGeometry.Space.isZero_rightDerived_comp_modulePushforward_iff`; and the latter is zero
because `W` is affine. -/
theorem isZero_rightDerived_globalSections_modulePushforward_of_isAffineHom
    {W X : AlgebraicSpaces B S hS} (g : W ⟶ X) (hg : IsAffineHom B S hS g.hom)
    (hW : IsAffineSpace B S hS W.1) (J : Modules.{u, u} B S hS W.1 W.2)
    (hJ : J.IsQuasicoherentOnSite) (p : ℕ) (hp : 0 < p) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O))).rightDerived p).obj
        ((modulePushforward B S hS g).obj J)) := by
  have := hasInjectiveResolutions_modules B S hS W.1 W.2
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  exact ((isZero_rightDerived_comp_modulePushforward_iff g J p).2
    (isZero_rightDerived_globalSections_of_isAffineSpace B S hS W hW J hJ p hp)).of_iso
      (cohomologyCollapseIsoOfIsAffineHomOfIsQuasicoherent B S hS g hg J hJ p).symm

end AlgebraicGeometry.Space

end
