/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedModulePullbackBaseChangeEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import SchemeTheory.Descent.AssociatedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import all AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange

/-!
# Pullback of modules across the small étale site of a represented space

For a morphism `g : T' ⟶ T` in the big fppf site over `S`, the equivalence between modules on the
small étale site of the scheme underlying `T` and modules on the small étale site of the algebraic
space `yoneda.obj T` intertwines the two pullbacks of modules along `g`.

## Main definitions

* `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalencePullbackIso`: the natural
  isomorphism between the two composites of an equivalence with a pullback along `g`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

section Represented

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

/-! ### The inverse image of modules across the identification of the sites -/

/-- The equivalence between modules on the small étale site of the scheme underlying `T` and
modules on the small étale site of `yoneda.obj T` intertwines the two pullbacks along `g`. -/
noncomputable def representedSmallEtaleModuleEquivalencePullbackIso :
    (representedSmallEtaleModuleEquivalence B S hS T).functor ⋙
        modulePullback B S hS (representedSpaceMap B S hS g) ≅
      SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g) ⋙
        (representedSmallEtaleModuleEquivalence B S hS T').functor :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (representedSmallEtaleModuleEquivalence B S hS T').counitIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (representedModulePullbackIso B S hS g
        (relativelyRepresentable_yoneda_map B S hS g)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (representedSmallEtaleModuleEquivalence B S hS T).unitIso.symm _ ≪≫
      Functor.leftUnitor _) _

end Represented

end AlgebraicGeometry.Space

end
