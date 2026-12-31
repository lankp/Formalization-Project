/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleDerivedBaseChangeEtaleSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeFromDegreeZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeMap

/-!
# Base change of the derived direct image along an étale morphism

For a cartesian square of algebraic spaces with `g : Y' ⟶ Y` étale, the base change map
`g^*Rf_* ⟶ Rf'_*(g')^*` is an isomorphism on `D⁺(𝒪_X)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] HasDerivedCategory.standard enoughInjectives_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X X' Y Y' : AlgebraicSpaces B S hS}

/-- For a cartesian square with `g` étale, `g^*f_*F ⟶ f'_*(g')^*F` is an isomorphism. -/
theorem isIso_toposModuleBaseChangeMap_app_of_isEtale {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (hg : IsEtale B S hS g.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((toposModuleBaseChangeMap f g f' g' sq.w).app F) := by
  have := isIso_moduleBaseChangeMap_of_isEtale B S hS g' f' f g sq hg
  have : IsIso ((moduleBaseChangeMap f g f' g' sq.w).app F) :=
    NatIso.isIso_app_of_isIso _ F
  rw [toposModuleBaseChangeMap_app_eq f g f' g' sq.w F]
  exact ((modulePullback B S hS g).mapIso ((modulePushforwardIso B S hS f).app F) ≪≫
    asIso ((moduleBaseChangeMap f g f' g' sq.w).app F) ≪≫
    ((modulePushforwardIso B S hS f').app
      ((modulePullback B S hS g').obj F)).symm).isIso_hom

/-- For a cartesian square with `g` étale, `g^*Rf_*M ⟶ Rf'_*(g')^*M` is an isomorphism for `M` in
`D⁺(𝒪_X)`. -/
theorem isIso_toposModuleDerivedBaseChangeMap_app_of_isEtale {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    [PreservesFiniteLimits (modulePullback B S hS g)]
    [PreservesFiniteColimits (modulePullback B S hS g)]
    [PreservesFiniteLimits (modulePullback B S hS g')]
    [PreservesFiniteColimits (modulePullback B S hS g')]
    (sq : IsPullback g' f' f g) (hg : IsEtale B S hS g.hom)
    (M : DerivedCategory.Plus (Modules.{u, u} B S hS X.1 X.2)) :
    IsIso ((toposModuleDerivedBaseChangeMap f g f' g' sq.w).app M) :=
  have := preservesInjectiveObjects_modulePullback_of_isEtale g'
    (isEtale_of_isPullback B S hS f' g' g f sq.flip hg)
  isIso_toposModuleDerivedBaseChangeMap_app_of_isIso_toposModuleBaseChangeMap_app_injective
    f g f' g' sq.w (fun N _ ↦ isIso_toposModuleBaseChangeMap_app_of_isEtale sq hg N) M

end AlgebraicGeometry.Space
