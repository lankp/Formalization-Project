/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/PicardDescent/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom

/-!
# Base change of algebraic spaces preserves fibre products of test schemes

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site.  The
base change `T ↦ X_T = X ×_Y T` along the test schemes over `Y` carries a square of test schemes
whose underlying square of schemes of the site is cartesian to a cartesian square of algebraic
spaces: `X_{T₁ ×_T T₂} = X_{T₁} ×_{X_T} X_{T₂}`.  This is the identification of the overlaps of
a base-changed covering with the base changes of the overlaps.

## Main results

* `AlgebraicGeometry.Space.isPullback_schemeSpaceFunctor_map`: the algebraic spaces represented
  by a cartesian square of schemes of the site form a cartesian square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The algebraic spaces represented by a cartesian square of schemes of the site form a
cartesian square.**  The Yoneda embedding preserves fibre products and the algebraic spaces are
a full subcategory of the presheaves. -/
theorem isPullback_schemeSpaceFunctor_map {P V W Z : BigFppfOver B S hS} {a : P ⟶ V}
    {b : P ⟶ W} {c : V ⟶ Z} {d : W ⟶ Z} (h : IsPullback a b c d) :
    IsPullback ((schemeSpaceFunctor B S hS).map a) ((schemeSpaceFunctor B S hS).map b)
      ((schemeSpaceFunctor B S hS).map c) ((schemeSpaceFunctor B S hS).map d) :=
  IsPullback.of_map_of_faithful (ObjectProperty.ι _) (h.map yoneda)

end AlgebraicGeometry.Space

end
