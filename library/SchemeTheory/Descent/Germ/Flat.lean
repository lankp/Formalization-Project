/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.Descent.Germ.Basic

/-!
# Flat morphisms of germs of schemes

## Main definitions

* `AlgebraicGeometry.MorphismOfGerms.IsFlat`: the homomorphism of local rings at the distinguished
  points is flat.

## References

* [Stacks Project, Tag 04NB](https://stacks.math.columbia.edu/tag/04NB)
* [Stacks Project, Tag 04ND](https://stacks.math.columbia.edu/tag/04ND)
-/

@[expose] public section

namespace AlgebraicGeometry

namespace MorphismOfGerms

universe u

/-- A morphism of germs is flat if it has a representative whose homomorphism of local rings at the
distinguished point is flat. -/
abbrev IsFlat {X S : GermOfScheme.{u}} (f : MorphismOfGerms X S) : Prop :=
  ∃ g : Representative X S, mk g = f ∧
    (g.hom.stalkMap ⟨X.point, g.mem_source⟩).hom.Flat

end MorphismOfGerms

end AlgebraicGeometry
