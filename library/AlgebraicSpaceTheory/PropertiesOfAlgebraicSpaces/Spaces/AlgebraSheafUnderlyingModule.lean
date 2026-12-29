/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlgebraSheafUnderlyingModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian

/-!
# The module underlying an algebra sheaf on an algebraic space, by restriction of scalars

Let `A` be a sheaf of commutative `𝒪_F`-algebras on the small étale site of an algebraic space
`F`.  `AlgebraicGeometry.Space.AlgebraSheaf.underlyingModule` builds the `𝒪_F`-module underlying
`A` by hand, from the sectionwise structure-algebra maps.  This file identifies it with the
sheaf of rings `A` regarded as a module over itself and restricted along the structure morphism.

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.ringSheafOfSite`: the sheaf of not necessarily
  commutative rings underlying an algebra sheaf.

## Implementation notes

The identification is an equality, holding by `rfl`. Only the single-universe case is stated, the
structure morphism of an algebra sheaf being a morphism of sheaves of rings only when the algebra
sections and the schemes live in the same universe.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space.AlgebraSheaf

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The sheaf of not necessarily commutative rings underlying an algebra sheaf on the small
étale site of an algebraic space: its sheaf of commutative rings with commutativity forgotten. -/
abbrev ringSheafOfSite (A : AlgebraSheaf.{u, m} B S hS F hF) :
    Sheaf (SmallEtale.topology B S hS F) RingCat.{m} :=
  (DCAG.SheafOfModules.Tensor.ringSheaf A.right)

end AlgebraicGeometry.Space.AlgebraSheaf

end
