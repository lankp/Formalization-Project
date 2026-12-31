/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne

/-!
# The pullback of an invertible module is invertible

## Main results

* `AlgebraicGeometry.Space.isInvertible_modulePullback_obj`: the pullback of an invertible module
  along a morphism of algebraic spaces is invertible.

## References

* [Stacks Project, Tag 0B8P](https://stacks.math.columbia.edu/tag/0B8P)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The pullback of an invertible `𝒪_Y`-module along a morphism `X ⟶ Y` of algebraic spaces is an
invertible `𝒪_X`-module. -/
theorem isInvertible_modulePullback_obj (f : X ⟶ Y) (L : Modules.{u, u} B S hS Y.1 Y.2)
    (hL : DCAG.SheafOfModules.IsInvertible (structureCommRings B S hS Y)
      (structureRingSheaf B S hS Y).property L) :
    DCAG.SheafOfModules.IsInvertible (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property ((modulePullback B S hS f).obj L) := by
  have key (Z : AlgebraicSpaces B S hS) :
      HasWeakSheafify (smallEtaleRingedTopos B S hS Z).J AddCommGrpCat.{u} ∧
        (smallEtaleRingedTopos B S hS Z).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    ⟨inferInstanceAs (HasWeakSheafify (SmallEtale.topology B S hS Z.1) AddCommGrpCat.{u}),
      inferInstanceAs ((SmallEtale.topology B S hS Z.1).WEqualsLocallyBijective AddCommGrpCat.{u})⟩
  obtain ⟨hX₁, hX₂⟩ := key X
  obtain ⟨hY₁, hY₂⟩ := key Y
  have h : DCAG.SheafOfModules.IsInvertible
      (smallEtaleRingedTopos B S hS Y).O.obj
      (structureRingSheaf B S hS Y).property L := hL
  exact DCAG.SheafOfModules.isInvertible_pullbackModules_obj
      (smallEtaleRingedToposModulesHom B S hS f) L

end AlgebraicGeometry.Space
