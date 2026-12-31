/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/Etale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import SchemeTheory.Descent.Germ.Basic

/-!
# Étale morphisms of germs of schemes

## Main definitions

* `AlgebraicGeometry.MorphismOfGerms.IsEtale`: a morphism of germs with an étale representative.

## References

* [Stacks Project, Tag 04QS](https://stacks.math.columbia.edu/tag/04QS)
-/

@[expose] public section

namespace AlgebraicGeometry

namespace MorphismOfGerms

universe u

/-- A morphism of germs is étale if it has an étale representative. -/
@[stacks 04QS "etale"]
abbrev IsEtale {X S : GermOfScheme.{u}} (f : MorphismOfGerms X S) : Prop :=
  ∃ g : Representative X S, mk g = f ∧ AlgebraicGeometry.Etale g.hom

end MorphismOfGerms

end AlgebraicGeometry
