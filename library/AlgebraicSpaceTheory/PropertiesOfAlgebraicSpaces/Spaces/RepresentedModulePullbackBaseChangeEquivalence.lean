/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedModulePullbackBaseChangeEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange

/-!
# Pullbacks of modules on the small étale sites of schemes and of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalencePullbackIso`: the equivalence of
  the modules on the small étale sites of a scheme $T$ and of $h_T$ commutes with pullbacks.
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

/-- For a morphism $g \colon T' \to T$ of schemes, the equivalences of the modules on the small
étale sites of $T$ and $h_T$ and of $T'$ and $h_{T'}$ commute with the pullbacks along $g$. -/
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
