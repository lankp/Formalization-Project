/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackEquivalenceOfIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange

/-!
# Pullback of modules along an isomorphism of algebraic spaces

An isomorphism `e : X ≅ Y` of algebraic spaces over `S` is étale in both directions, so the
étale pullbacks of modules along `e.hom` and `e.inv` are defined, and by the unit and
composition laws of étale pullback they are quasi-inverse to each other. This file records the
resulting equivalence `Mod(𝒪_Y) ≌ Mod(𝒪_X)` and the equivalence `D(𝒪_Y) ≌ D(𝒪_X)` it induces
on unbounded derived categories.

## Main results

* `AlgebraicGeometry.Space.isEtale_hom_of_isIso`: an isomorphism of algebraic spaces is étale.
-/

@[expose] public noncomputable section

open CategoryTheory

universe w₁ w₂ u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An isomorphism of algebraic spaces over `S` is étale. -/
theorem isEtale_hom_of_isIso {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) [IsIso f] :
    IsEtale B S hS f.hom :=
  have : IsIso f.hom := Functor.map_isIso (ObjectProperty.ι _) f
  isEtale_of_isIso B S hS f.hom

end AlgebraicGeometry.Space

end
