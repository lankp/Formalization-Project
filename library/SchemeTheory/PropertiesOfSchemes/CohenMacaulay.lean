/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/CohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohen–Macaulay schemes

## Main definitions

* `AlgebraicGeometry.IsCohenMacaulay`: a scheme is Cohen–Macaulay if every point has an affine open
  neighbourhood whose ring of sections is Noetherian and Cohen–Macaulay.

## References

* [Stacks Project, Tag 02IO](https://stacks.math.columbia.edu/tag/02IO)
-/

public section

universe u

namespace AlgebraicGeometry

/-- A scheme is Cohen–Macaulay if every point has an affine open neighbourhood whose ring of
sections is Noetherian and Cohen–Macaulay ([Stacks, Tag 02IO]). -/
@[stacks 02IO, ega "IV 5.7.1"]
def IsCohenMacaulay (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
    ∃ h : IsNoetherianRing Γ(X, U.val),
      @IsCohenMacaulayRing Γ(X, U.val) _ h

/-- A scheme is Cohen–Macaulay if and only if every point has an affine open neighbourhood whose
ring of sections is Noetherian and Cohen–Macaulay. -/
@[simp] theorem isCohenMacaulay_iff (X : Scheme.{u}) :
    IsCohenMacaulay X ↔
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
        ∃ h : IsNoetherianRing Γ(X, U.val),
          @IsCohenMacaulayRing Γ(X, U.val) _ h :=
  Iff.rfl

end AlgebraicGeometry

end
