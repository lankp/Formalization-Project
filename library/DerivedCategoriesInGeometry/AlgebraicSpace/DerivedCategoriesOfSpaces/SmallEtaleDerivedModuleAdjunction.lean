/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The derived pullbacks around a commutative square of algebraic spaces

AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso` identifies
`Lf^* ⋙ L(g')^*` with the derived pullback along `f' ≫ g`, for a commutative square
`g' ≫ f = f' ≫ g`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso_hom`: this isomorphism is the
  composition isomorphism of derived pullbacks followed by the equality of the two composites.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y X' Y' : AlgebraicSpaces B S hS}

/-- The identification of the derived pullbacks around a commutative square is the composition
isomorphism `Lf^* ⋙ L(g')^* ≅ L(g' ≫ f)^*` followed by the equality `g' ≫ f = f' ≫ g`. -/
theorem smallEtaleDerivedModulePullbackSquareIso_hom (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g) :
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w).hom =
      (smallEtaleDerivedModulePullbackCompIso B S hS g' f).hom ≫
        eqToHom (congrArg (fun k ↦ smallEtaleDerivedModulePullback B S hS k) w) :=
  rfl

end AlgebraicGeometry.Space
