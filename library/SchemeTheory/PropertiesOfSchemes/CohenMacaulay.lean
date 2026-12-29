/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/CohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohen–Macaulay schemes

A scheme is Cohen–Macaulay when every point has an affine open neighbourhood whose ring of
sections is Noetherian and Cohen–Macaulay.

## Main definitions

* `AlgebraicGeometry.IsCohenMacaulay` is the Cohen–Macaulay property for schemes.

## Main results

* `AlgebraicGeometry.isCohenMacaulay_iff` is the pointwise affine-neighbourhood
  characterization.

## Implementation notes

Affine open neighbourhoods are represented by `X.affineOpens`. The Noetherian structure on the
ring of sections is included in the existential data because `IsCohenMacaulayRing`, the predicate
of Stacks Project Tag 00NC, takes it as a typeclass argument. The named predicate is a definition
boundary; clients can rewrite with `isCohenMacaulay_iff` or apply
`IsCohenMacaulay.exists_affineOpen` without unfolding it. The empty-scheme behavior is exposed in
the more general typeclass form `isCohenMacaulay_of_isEmpty`.

## References

* [Stacks Project, Tag 02IO](https://stacks.math.columbia.edu/tag/02IO)
-/

public section

universe u

namespace AlgebraicGeometry

/-- **Cohen–Macaulay scheme.** A scheme `X` is Cohen–Macaulay if every point belongs to an
affine open `U` whose ring of sections `Γ(X, U)` is Noetherian and Cohen–Macaulay. -/
@[stacks 02IO, ega "IV 5.7.1"] public def IsCohenMacaulay (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
    ∃ h : IsNoetherianRing Γ(X, U.val),
      @IsCohenMacaulayRing Γ(X, U.val) _ h

/-- The pointwise affine-neighbourhood characterization of a Cohen–Macaulay scheme. -/
@[simp] public theorem isCohenMacaulay_iff (X : Scheme.{u}) :
    IsCohenMacaulay X ↔
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
        ∃ h : IsNoetherianRing Γ(X, U.val),
          @IsCohenMacaulayRing Γ(X, U.val) _ h :=
  Iff.rfl

end AlgebraicGeometry

end
