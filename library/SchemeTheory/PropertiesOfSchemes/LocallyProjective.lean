/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/LocallyProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Locally projective modules

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsLocallyProjective`: the sections over every affine open are
  projective.

## Implementation notes

The Stacks Project defines the notion for quasi-coherent modules; quasi-coherence is a separate
hypothesis here.  The universe of the sections is independent of that of the scheme.

## References

* [Stacks Project, Tag 05JP](https://stacks.math.columbia.edu/tag/05JP)
-/

@[expose] public section

open AlgebraicGeometry

universe u m

namespace AlgebraicGeometry.Scheme.Modules

/-- A sheaf of modules on a scheme is locally projective if its sections over every affine open are
projective over the ring of functions there.  It is an abbreviation, since it is applied to affine
opens directly. -/
@[stacks 05JP]
abbrev IsLocallyProjective {X : Scheme.{u}}
    (M : SheafOfModules.{m} X.ringCatSheaf) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U →
    @Module.Projective Γ(X, U) _ (M.val.obj (.op U)) _ (M.val.obj (.op U)).isModule

end AlgebraicGeometry.Scheme.Modules
