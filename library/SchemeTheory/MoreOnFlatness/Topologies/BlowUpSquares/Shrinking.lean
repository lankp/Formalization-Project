/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BlowUpSquares/Shrinking.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.IsomorphismAwayFromCenter

/-!
# Shrinking the modification of an almost blowup square

Let `I` be a quasi-coherent ideal sheaf on `X` and let `b : X' ⟶ X` be the modification of an
almost blowup square with centre `I`. A finitely presented closed subscheme `W ⊆ X'`, cut out
by `J`, contains the complement of the exceptional subscheme exactly when `J` is contained in
the ideal of sections supported on that subscheme, and that in turn happens exactly when `W`,
with the inverse image of the centre, is again an almost blowup square for `I`.

The first equivalence is `AlgebraicGeometry.isIso_restrict_iff_le_supportedSectionsIdeal`, which
needs neither finite presentation nor an almost blowup square; the second is
`AlgebraicGeometry.le_supportedSectionsIdeal_iff_isAlmostBlowUpSquare`.

## Main results

* `AlgebraicGeometry.le_ker_iff_comap_eq_bot`: an ideal sheaf is contained in the kernel of a
  morphism exactly when its inverse image along that morphism vanishes.

## Implementation notes

Both ideals in `AlgebraicGeometry.supportedSectionsIdeal_map_of_restrict_isIso` are kernels of
the inclusions of the open complements, by
`AlgebraicGeometry.supportedSectionsIdeal_eq_complementKernel`, and the two inclusions differ by
the restriction of the morphism over the complement, so the pushforward is a kernel that may be
cancelled against an isomorphism.

In `AlgebraicGeometry.le_supportedSectionsIdeal_iff_isAlmostBlowUpSquare` the blowup
identification for the smaller square is obtained from the one for the given square: the ideal
of supported sections of the smaller modification pushes forward to that of the given one, so the
two closed subschemes they cut out have the same kernel over `X'` and are therefore identified
over `X`. The converse direction only needs that both modifications are isomorphisms away from
the centre, which forces the inclusion of the smaller one to be an isomorphism there too.

## References

* [Stacks Project, Tag 0EV8](https://stacks.math.columbia.edu/tag/0EV8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An ideal sheaf is contained in the kernel of a morphism exactly when its inverse image along
that morphism is the zero ideal. -/
public theorem le_ker_iff_comap_eq_bot {X Y : Scheme.{u}} (J : X.IdealSheafData) (f : Y ⟶ X) :
    J ≤ f.ker ↔ J.comap f = ⊥ := by
  rw [← Scheme.IdealSheafData.map_bot f, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]

end AlgebraicGeometry

end
