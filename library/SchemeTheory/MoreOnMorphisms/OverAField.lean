/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/OverAField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget

/-!
# Cohen–Macaulay schemes over a field

Over a base whose residue field inclusions are isomorphisms — the spectrum of a field being the
case of interest — the scheme-theoretic fibres of a morphism are the source of the morphism
itself. Consequently such a scheme is Cohen–Macaulay exactly when every fibre of its structure
morphism is.

## Main results

* `AlgebraicGeometry.isIso_fiberι_of_isIso_fromSpecResidueField`: the inclusion of a fibre is
  an isomorphism when the residue field inclusion at the point is.

## References

* [Stacks Project, Tag 02IO](https://stacks.math.columbia.edu/tag/02IO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The inclusion of the scheme-theoretic fibre of a morphism at a point of its target is an
isomorphism when the inclusion of the residue field at that point is. -/
theorem isIso_fiberι_of_isIso_fromSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (hy : IsIso (Y.fromSpecResidueField y)) : IsIso (f.fiberι y) := by
  have := hy
  change IsIso (pullback.fst f (Y.fromSpecResidueField y))
  infer_instance

end AlgebraicGeometry

end
