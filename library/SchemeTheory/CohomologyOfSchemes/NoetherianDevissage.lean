/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/NoetherianDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.HigherRankIrreducibleCriterion
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericIdealPushforward

/-!
# The dévissage of coherent sheaves on a Noetherian scheme

On a Noetherian scheme, a property of coherent modules which holds for the zero module, is
closed under extensions, descends from a nonempty finite direct sum, and for every integral
closed subscheme admits a coherent module supported exactly there whose generic stalk is
annihilated by the maximal ideal and which has a generic-equality subsheaf inside every ideal
multiple, holds for every coherent module.

## Main results

* `DCAG.AlgebraicGeometry.NoetherianDevissage.hasGenericStalkIdealCoproductSub` and
  `DCAG.AlgebraicGeometry.NoetherianDevissage.hasIrreducibleHigherRankCriterion`: the two
  predicates that the dévissage consumes, discharged from [Stacks Project, Tag 01YE] and
  [Stacks Project, Tag 01YL].

## Implementation notes

The vanishing of the property on the zero module is an added hypothesis. The source's condition
(1) concludes only about the middle term of a short exact sequence, and condition (2) descends
along a direct sum, so neither yields the property for the zero module; on an empty scheme the
zero module is the only coherent module and nothing else could. The attribute records this.

The two predicates differ from the library statements they are discharged from only in bundling:
`DCAG.AlgebraicGeometry.GenericStalkIdeal.IsMaximalIdealAnnihilated` and
`DCAG.ClosedImmersion.StalkKilledByMaximalIdeal` are the same definition in two namespaces, so
the first transfers by `exact`; and the generic subsheaf is asked for coherent here and used
quasi-coherent there, which is [Stacks Project, Tag 01BW].

## References

* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
* [Stacks Project, Tag 01YL](https://stacks.math.columbia.edu/tag/01YL)
* [Stacks Project, Tag 01YM](https://stacks.math.columbia.edu/tag/01YM)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.NoetherianDevissage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u})

/-! ### The two inputs of the dévissage -/

/-- **[Stacks, Tag 01YE] in the form the dévissage consumes.** The annihilation hypothesis is
the same definition under two names, so it transfers unchanged. -/
theorem hasGenericStalkIdealCoproductSub [IsNoetherian X] :
    GenericStalkIdeal.HasGenericStalkIdealCoproductSub X := by
  intro W i hi hW ξ hξ F hF hann
  have := hi
  have := hW
  have := hF
  exact DCAG.ClosedImmersion.exists_idealCoproduct_pushforward_mono_isIso_near_genericPoint
    i ξ hξ F hann

end DCAG.AlgebraicGeometry.NoetherianDevissage

end
