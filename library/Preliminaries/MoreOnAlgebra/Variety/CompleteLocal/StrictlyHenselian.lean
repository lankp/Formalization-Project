/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/CompleteLocal/StrictlyHenselian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Strictly henselian local rings

## Main definitions

* `StrictlyHenselianLocalRing`: henselian local rings with a separably closed residue field.

## References

* [Stacks Project, Tag 03QK](https://stacks.math.columbia.edu/tag/03QK)
-/

@[expose] public section

/-- A strictly henselian local ring is a henselian local ring with a separably closed residue field.
See also [SGA, 7 XIII 0.2], [SGA, 7 I 0.0.2]. -/
@[stacks 03QK, sga "4 VIII 4.2" "(i)"]
class StrictlyHenselianLocalRing (R : Type*) [CommRing R] : Prop extends
  HenselianLocalRing R, IsSepClosed (IsLocalRing.ResidueField R)
