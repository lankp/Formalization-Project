/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/UniversalHomeomorphism/Reduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The reduction of a scheme and universal homeomorphisms

* `AlgebraicGeometry.universalHomeomorphism_nilradical_subschemeι`: the closed immersion of the
  reduction of a scheme is a universal homeomorphism.

## References

* [Stacks Project, Tag 054M](https://stacks.math.columbia.edu/tag/054M)
* [EGA IV, Proposition 2.4.8]
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- **Stacks 054M.** The closed immersion of the reduction of a scheme is a universal homeomorphism.
-/
@[stacks 054M, ega "IV 2.4.8" "(ii) univ. homeo"]
instance universalHomeomorphism_nilradical_subschemeι (X : Scheme.{u}) :
    UniversalHomeomorphism X.nilradical.subschemeι :=
  (universalHomeomorphism_iff_integral_universallyInjective_surjective _).2
    ⟨inferInstance, inferInstance, by
      simp [surjective_iff, ← Set.range_eq_univ, Scheme.IdealSheafData.range_subschemeι,
        Scheme.support_nilradical]⟩

end AlgebraicGeometry

end
