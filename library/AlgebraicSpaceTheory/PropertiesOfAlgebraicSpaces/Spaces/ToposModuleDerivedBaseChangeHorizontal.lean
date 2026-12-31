/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleDerivedBaseChangeHorizontal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeHorizontal
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangePasting
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# Horizontal pasting of the derived base change map of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.toposModuleDerivedBaseChange_horizontal`: for two commutative squares of
  algebraic spaces with a common vertical edge, the derived base change map of the rectangle at an
  object of `D⁺(𝒪_X)` is the composite of those of the two squares.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] HasDerivedCategory.standard enoughInjectives_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (f'' : X'' ⟶ Y'') (g : Y' ⟶ Y) (g' : X' ⟶ X) (h : Y'' ⟶ Y') (g'' : X'' ⟶ X')
    [PreservesFiniteLimits (modulePullback B S hS g)]
    [PreservesFiniteColimits (modulePullback B S hS g)]
    [PreservesFiniteLimits (modulePullback B S hS h)]
    [PreservesFiniteColimits (modulePullback B S hS h)]
    [PreservesFiniteLimits (modulePullback B S hS (h ≫ g))]
    [PreservesFiniteColimits (modulePullback B S hS (h ≫ g))]
    [PreservesFiniteLimits (modulePullback B S hS g'')]
    [PreservesFiniteColimits (modulePullback B S hS g'')]

/-- For two commutative squares of algebraic spaces with a common vertical edge, the derived base
change map of the rectangle at an object of `D⁺(𝒪_X)` is the composite of those of the two squares,
up to the comparisons of the derived inverse images along the composite horizontal morphisms. -/
theorem toposModuleDerivedBaseChange_horizontal (comm : g' ≫ f = f' ≫ g)
    (comm' : g'' ≫ f' = f'' ≫ h)
    (M : DerivedCategory.Plus (Modules.{u, u} B S hS X.1 X.2)) :
    (DCAG.Cohomology.BaseChange.derived (toposModulePushforward f) (toposModulePushforward f'')
          (modulePullback B S hS (h ≫ g)) (modulePullback B S hS (g'' ≫ g'))
          (toposModuleBaseChangeMap f (h ≫ g) f'' (g'' ≫ g')
            (pasteBaseComm f g f' g' h f'' g'' comm comm'))
          (asIso (modulePullback B S hS (h ≫ g)).rightDerivedFunctorPlusUnith)).app M =
      (Functor.rightDerivedFunctorPlusCompIsoOfExact (modulePullback B S hS g)
            (modulePullback B S hS h) (modulePullback B S hS (h ≫ g))
            (modulePullbackCompIso B S hS h g)).inv.app
          ((toposModulePushforward f).rightDerivedFunctorPlus.obj M) ≫
        (modulePullback B S hS h).rightDerivedFunctorPlus.map
            ((DCAG.Cohomology.BaseChange.derived (toposModulePushforward f)
              (toposModulePushforward f')
              (modulePullback B S hS g) (modulePullback B S hS g')
              (toposModuleBaseChangeMap f g f' g' comm)
              (asIso (modulePullback B S hS g).rightDerivedFunctorPlusUnith)).app M) ≫
          (DCAG.Cohomology.BaseChange.derived (toposModulePushforward f')
              (toposModulePushforward f'')
              (modulePullback B S hS h) (modulePullback B S hS g'')
              (toposModuleBaseChangeMap f' h f'' g'' comm')
              (asIso (modulePullback B S hS h).rightDerivedFunctorPlusUnith)).app
              ((modulePullback B S hS g').rightDerivedFunctorPlus.obj M) ≫
            (toposModulePushforward f'').rightDerivedFunctorPlus.map
              ((Functor.rightDerivedFunctorPlusCompIsoOfExact (modulePullback B S hS g')
                (modulePullback B S hS g'') (modulePullback B S hS (g'' ≫ g'))
                (modulePullbackCompIso B S hS g'' g')).hom.app M) :=
  DCAG.Cohomology.BaseChange.derived_eq_derivedPaste_app
    (A₀ := Modules.{u, u} B S hS X.1 X.2) (A₁ := Modules.{u, u} B S hS X'.1 X'.2)
    (A₂ := Modules.{u, u} B S hS X''.1 X''.2) (B₀ := Modules.{u, u} B S hS Y.1 Y.2)
    (B₁ := Modules.{u, u} B S hS Y'.1 Y'.2) (B₂ := Modules.{u, u} B S hS Y''.1 Y''.2)
    (toposModulePushforward f) (toposModulePushforward f') (toposModulePushforward f'')
    (modulePullback B S hS g) (modulePullback B S hS h) (modulePullback B S hS (h ≫ g))
    (modulePullback B S hS g') (modulePullback B S hS g'') (modulePullback B S hS (g'' ≫ g'))
    (modulePullbackCompIso B S hS h g) (modulePullbackCompIso B S hS g'' g')
    (toposModuleBaseChangeMap f (h ≫ g) f'' (g'' ≫ g')
      (pasteBaseComm f g f' g' h f'' g'' comm comm'))
    (toposModuleBaseChangeMap f g f' g' comm)
    (toposModuleBaseChangeMap f' h f'' g'' comm')
    (toposModuleBaseChangeMap_horizontal f f' f'' g g' h g'' comm comm') M

end AlgebraicGeometry.Space
