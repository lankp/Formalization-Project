/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianSpaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty

/-!
# Noetherian algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsNoetherian`: an algebraic space over `S` is Noetherian if it is
  quasi-compact, quasi-separated and locally Noetherian.

## References

* [Stacks Project, Tag 03EA](https://stacks.math.columbia.edu/tag/03EA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An algebraic space over `S` is Noetherian if it is quasi-compact, quasi-separated and locally
Noetherian. -/
@[stacks 03EA]
abbrev IsNoetherian
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  IsQuasiCompactSpace B S hS F ∧
    IsAbsolutelyQuasiSeparated B S hS F ∧
      HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsLocallyNoetherian X)

end AlgebraicGeometry.Space

end
