/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ImmersionTwistGapUniform.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample
public import SchemeTheory.MorphismsOfSchemes.VeryAmplePowersUniformDegree.Basic

/-!
# Stacks Tag 01VS holds in every situation

`DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform` is Tag 01VS quantified over the
situation, which is the form Tag 01VU's proof needs: it applies Tag 01VT to the restriction of a
morphism over each member of an affine covering of the base, a different situation each time.
It is a theorem, not a hypothesis, because an ample invertible module generates a twist gap at
every stalk.

## Main results

* `DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform`: the uniform twist-gap
  statement holds, with no hypothesis.

## Implementation notes

Three modules of the ample cluster each proved this, in their own namespaces and from the same
one-line application of `DCAG.StalkwiseGeneration.immersionTwistGap_of_isAmple`. It lives here
instead, in the namespace of the predicate it discharges, in a module importing only the
predicate and that lemma -- which every one of those modules already reaches, so the merge costs
no module in any of their closures.
-/

@[expose] public section

universe u

namespace DCAG.VeryAmplePowersUniformDegree

/-- **Stacks Tag 01VS, in every situation.** An ample invertible module generates a twist gap at
every stalk, so the uniform statement holds with no hypothesis. -/
public theorem immersionTwistGapUniform : ImmersionTwistGapUniform.{u} :=
  fun _ _ g N _ hN hg =>
    DCAG.StalkwiseGeneration.immersionTwistGap_of_isAmple g N hN hN hg

end DCAG.VeryAmplePowersUniformDegree

end
