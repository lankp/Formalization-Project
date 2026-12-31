/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UnramifiedQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties

/-!
# Unramified morphisms of algebraic spaces are locally quasi-finite

## Main results

* `AlgebraicGeometry.Space.isLocallyQuasiFinite_of_isUnramified`: **Stacks 05W0**, the global
  statement.

## References

* [Stacks Project, Tag 05W0](https://stacks.math.columbia.edu/tag/05W0)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 05W0**, the global statement. An unramified morphism of algebraic spaces is locally
quasi-finite. -/
@[stacks 05W0 "global consequence", ega "IV 17.4.3"]
theorem isLocallyQuasiFinite_of_isUnramified {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (h : IsUnramified B S hS f) :
    IsLocallyQuasiFinite B S hS f :=
  holdsOnEveryEtaleChart_mono B S hS
    (fun g hg ↦ by
      have : AlgebraicGeometry.Unramified g := hg
      exact ⟨inferInstance, inferInstance⟩)
    h

end AlgebraicGeometry.Space

end
