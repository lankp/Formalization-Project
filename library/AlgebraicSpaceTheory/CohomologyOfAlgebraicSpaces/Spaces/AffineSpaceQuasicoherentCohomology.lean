/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineSpaceQuasicoherentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismHigherDirectImageVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicRepresentableComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward

/-!
# Cohomology of direct images from an affine algebraic space

## References

* [Stacks Project, Tag 0D2U](https://stacks.math.columbia.edu/tag/0D2U)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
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

/-- The right derived functors of `F` followed by a restriction of scalars vanish where those of `F`
do. -/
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

/-- For `g : W ⟶ X`, the `p`-th derived functor of `Γ(X, g_* -)` vanishes at `𝓜` if and only if
`H^p(W, 𝓜) = 0`. -/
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

/-- Let `g : W ⟶ X` be affine, `W` affine and `𝓙` quasi-coherent. Then `H^p(X, g_* 𝓙) = 0` for `p >
0`. -/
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
      (cohomologyCollapseIsoOfIsAffineHom B S hS g hg J hJ p).symm

end AlgebraicGeometry.Space
