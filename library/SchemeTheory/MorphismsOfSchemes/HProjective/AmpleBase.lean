/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjective/AmpleBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AmplePullback.TensorLargePowers
public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjectiveOfHQuasiProjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-projective morphisms over a base with an ample invertible module

Over a base carrying an ample invertible module every quasi-projective morphism is
H-quasi-projective: the relatively ample module of quasi-projectivity and the ample module of the
base combine into an absolutely ample invertible module on the source, and an absolutely ample
module on a source of finite type gives a quasi-compact immersion into a projective space over the
base.

## Main results

* `DCAG.HProjective.exists_isAmple_of_isAffine`: an affine scheme carries an ample invertible
  module, so the hypothesis on the base is satisfiable.

## Implementation notes

The two ingredients are `DCAG.AmplePullbackDatum.eventualAffineDatumUniform`, which makes
`L ⊗ f^* M ^⊗ a` ample for large `a`, and
`DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform`, which turns an absolutely ample
module on a source of finite type into an immersion into projective space over the base.

The two spellings of quasi-projectivity are interchanged by
`DCAG.HProjective.modulesIsQuasiProjective_iff_isQuasiProjective`, and the two spellings of
H-quasi-projectivity differ only in how the structure morphism of `ℙⁿ_S` is written, which is the
same morphism by `rfl`.

## References

* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace DCAG.HProjective

/-- An affine scheme admits an ample invertible module, namely its structure sheaf. This is the
hypothesis on the base of the theorem below, so that hypothesis holds of something. -/
theorem exists_isAmple_of_isAffine (S : Scheme.{u}) [IsAffine S] :
    ∃ (M : S.Modules) (h : DCAG.Ample.IsInvertibleModule S M),
      letI := h; DCAG.Ample.IsAmple S M :=
  ⟨DCAG.Ample.unitModule S, DCAG.Ample.isInvertibleModule_unit S,
    DCAG.Ample.isAmple_unitModule_of_isAffine S⟩

end DCAG.HProjective

end
