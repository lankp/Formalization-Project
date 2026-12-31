/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/PicardDescent/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Fibre products of represented algebraic spaces

## Main results

* `Space.isPullback_schemeSpaceFunctor_map`: the functor from the schemes of the site to algebraic
  spaces preserves cartesian squares.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The functor from the schemes of the site to algebraic spaces preserves cartesian squares. -/
theorem isPullback_schemeSpaceFunctor_map {P V W Z : BigFppfOver B S hS} {a : P ⟶ V}
    {b : P ⟶ W} {c : V ⟶ Z} {d : W ⟶ Z} (h : IsPullback a b c d) :
    IsPullback ((schemeSpaceFunctor B S hS).map a) ((schemeSpaceFunctor B S hS).map b)
      ((schemeSpaceFunctor B S hS).map c) ((schemeSpaceFunctor B S hS).map d) :=
  IsPullback.of_map_of_faithful (ObjectProperty.ι _) (h.map yoneda)

end AlgebraicGeometry.Space
