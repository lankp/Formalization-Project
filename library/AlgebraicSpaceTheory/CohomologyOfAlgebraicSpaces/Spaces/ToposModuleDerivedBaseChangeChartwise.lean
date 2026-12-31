/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleDerivedBaseChangeChartwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartwiseDerivedIsomorphismDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartwiseIsomorphismDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeMap
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import SchemeTheory.CohomologyOfSchemes.FlatModuleCohomologyBaseChange.DerivedLocality
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare

/-!
# The base change map of composed squares
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] enoughInjectives_modules

attribute [local instance] chartwiseLocalityHasDerivedCategory

/-- If `a ≫ b ≫ c ≫ d`, `a`, `c` and `d` are isomorphisms, then so is `b`. -/
private theorem isIso_second_of_isIso_comp_four {C : Type*} [Category C] {W X Y Z T : C}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (d : Z ⟶ T) [IsIso a] [IsIso c] [IsIso d]
    (habcd : IsIso (a ≫ b ≫ c ≫ d)) : IsIso b := by
  have := habcd
  have : IsIso (b ≫ c ≫ d) := IsIso.of_isIso_comp_left a (b ≫ c ≫ d)
  exact IsIso.of_isIso_comp_right b (c ≫ d)

/-! ### Composed squares -/

section Paste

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

/-- If the base change maps of a composed square at `M` and of the second square at `(g')^*M` are
isomorphisms, then so is the inverse image along `h` of that of the first square at `M`. -/
theorem isIso_rightDerivedFunctorPlus_map_toposModuleDerivedBaseChangeMap_app
    (comm : g' ≫ f = f' ≫ g) (comm' : g'' ≫ f' = f'' ≫ h)
    (M : DerivedCategory.Plus (Modules.{u, u} B S hS X.1 X.2))
    (hrect : IsIso ((toposModuleDerivedBaseChangeMap f (h ≫ g) f'' (g'' ≫ g')
      (pasteBaseComm f g f' g' h f'' g'' comm comm')).app M))
    (hchart : IsIso ((toposModuleDerivedBaseChangeMap f' h f'' g'' comm').app
      ((modulePullback B S hS g').rightDerivedFunctorPlus.obj M))) :
    IsIso ((modulePullback B S hS h).rightDerivedFunctorPlus.map
      ((toposModuleDerivedBaseChangeMap f g f' g' comm).app M)) := by
  have hpaste := toposModuleDerivedBaseChangeMap_horizontal f f' f'' g g' h g'' comm comm' M
  rw [hpaste] at hrect
  have := hchart
  exact isIso_second_of_isIso_comp_four _ _ _ _ hrect

end Paste

/-! ### Inverse images on charts -/

section Chartwise

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The inverse image of modules on an étale chart preserves finite limits. -/
local instance chartwiseReductionPreservesFiniteLimits {Z : AlgebraicSpaces B S hS}
    (V : SmallEtale B S hS Z.obj) :
    PreservesFiniteLimits (modulePullback B S hS (chartToSpace B S hS Z V)) :=
  ((exactFunctor_iff _).1 (exactFunctor_modulePullback_of_isFlat B S hS
    (chartToSpace B S hS Z V)
    ((isFlat_iff_smallEtaleRingedToposHom_isFlat B S hS (chartToSpace B S hS Z V)).1
      (isFlat_of_isEtale B S hS (isEtale_chartToSpace B S hS Z V))))).1

/-- The inverse image of modules on an étale chart preserves finite colimits. -/
local instance chartwiseReductionPreservesFiniteColimits {Z : AlgebraicSpaces B S hS}
    (V : SmallEtale B S hS Z.obj) :
    PreservesFiniteColimits (modulePullback B S hS (chartToSpace B S hS Z V)) :=
  ((exactFunctor_iff _).1 (exactFunctor_modulePullback_of_isFlat B S hS
    (chartToSpace B S hS Z V)
    ((isFlat_iff_smallEtaleRingedToposHom_isFlat B S hS (chartToSpace B S hS Z V)).1
      (isFlat_of_isEtale B S hS (isEtale_chartToSpace B S hS Z V))))).2

end Chartwise

end AlgebraicGeometry.Space
