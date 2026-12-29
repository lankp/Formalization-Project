/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/Syntomic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Smooth
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Smooth ring maps are locally standard smooth and syntomic

Let `R → S` be a smooth ring map. Then `Spec(S)` is covered by standard opens `D(g)` with each
`S_g` standard smooth over `R`, and `R → S` is syntomic. The cover is
`Algebra.Smooth.exists_span_eq_top_isStandardSmooth`. For syntomicity: `R → S` is flat and of
finite presentation, and each fibre `κ(p) ⊗_R S` is smooth over the field `κ(p)`, hence a local
complete intersection over `κ(p)` by Lemma 00T5.

## References

* [Stacks Project, Tag 00TA](https://stacks.math.columbia.edu/tag/00TA)
-/

@[expose] public section

namespace Algebra.Smooth

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- A smooth algebra is syntomic. -/
theorem syntomic [Smooth R S] : Syntomic R S where
  isLocalCompleteIntersection_fiber p _ := isLocalCompleteIntersection_of_smooth _ _

end Algebra.Smooth
