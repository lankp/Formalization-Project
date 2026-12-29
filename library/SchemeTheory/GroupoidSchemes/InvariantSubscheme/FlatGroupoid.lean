/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/InvariantSubscheme/FlatGroupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpen
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram

/-!
# Invariant open neighbourhoods of quasi-compact opens in a flat groupoid

Let `G` be a groupoid scheme whose source and target maps are quasi-compact and flat and whose
object scheme is quasi-separated.  Then every quasi-compact open `W` of the object scheme is
contained in an invariant open which is in turn contained in a quasi-compact open.

## Implementation notes

The inclusions are expressed in the order on open subsets of the object scheme; the inclusion of
the outer open into the object scheme is automatic.

## References

* [Stacks Project, Tag 0APB](https://stacks.math.columbia.edu/tag/0APB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace DCAG.Groupoids

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}}

/-- The source of the inverse of an arrow is the target of that arrow. -/
theorem source_inverse_apply (G : GroupoidScheme S) (r : G.arrows.left) :
    G.source.left.base (G.inverse.left.base r) = G.target.left.base r := by
  simpa [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] using
    congrArg (fun f => f.left.base r) G.source_inverse

end AlgebraicGeometry.GroupoidScheme

end
