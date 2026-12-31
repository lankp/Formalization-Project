/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/SeparatedAndClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge

/-!
# The relative diagonal is locally of finite type

## Main results

* `isLocallyOfFiniteType_pullback_diagonal`: the diagonal `X ⟶ X ×_Y X` of a morphism of algebraic
  spaces is locally of finite type.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- The diagonal of a morphism of algebraic spaces is locally of finite type. -/
theorem isLocallyOfFiniteType_pullback_diagonal (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (f : X ⟶ Y) : IsLocallyOfFiniteType B S hS (pullback.diagonal f) :=
  presheafImpliesHoldsOnEveryEtaleChart_locallyOfFiniteType B S hS _
    (presheaf_of_isPullback B S hS (isPullback_pullbackDiagonal_diag B S hS f)
      (presheaf_locallyOfFiniteType_diag B S hS X hX))

end AlgebraicGeometry.Space
