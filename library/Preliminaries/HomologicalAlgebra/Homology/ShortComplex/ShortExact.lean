/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Homology/ShortComplex/ShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Preliminaries.Tags.StacksAttribute

/-!
# Short exact sequences

## Main results

* `CategoryTheory.ShortComplex.shortExact_mk_cokernel_π`: a monomorphism and its cokernel are a
  short exact sequence.
* `CategoryTheory.ShortComplex.shortExact_mk_kernel_ι`: an epimorphism and its kernel are a short
  exact sequence.

## References

* [Stacks Project, Tag 010E](https://stacks.math.columbia.edu/tag/010E)
* [Stacks Project, Tag 010J](https://stacks.math.columbia.edu/tag/010J)
-/

@[expose] public section

add_to_stacks 010E CategoryTheory.ShortComplex.ShortExact
add_to_stacks 010J CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ShortComplex

open Limits

variable {C : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]

/-- A monomorphism and its cokernel are a short exact sequence. -/
lemma shortExact_mk_cokernel_π {Y W : C} (m : Y ⟶ W) [Mono m] [HasCokernel m] :
    (ShortComplex.mk m (cokernel.π m) (cokernel.condition m)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel m)

/-- An epimorphism and its kernel are a short exact sequence. -/
lemma shortExact_mk_kernel_ι {W Z : C} (e : W ⟶ Z) [Epi e] [HasKernel e] :
    (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel e)

end CategoryTheory.ShortComplex
