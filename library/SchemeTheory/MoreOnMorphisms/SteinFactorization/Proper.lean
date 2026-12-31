/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/Proper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.Tags.StacksAttribute

/-!
# The Stein factorization of a proper morphism

## Main results

* `DCAG.SteinFactorization.isProper_toNormalization`: the first morphism `X ⟶ S'` of the
  factorization of a proper morphism is proper.

## References

* [Stacks Project, Tag 03H2](https://stacks.math.columbia.edu/tag/03H2)
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.SteinFactorization

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]


/-- For `f : X ⟶ S` proper, the morphism from `X` to the normalization of `S` in `X` is proper. -/
@[stacks 03H2 "proper_first_map"]
public theorem isProper_toNormalization : IsProper f.toNormalization := by
  have : IsProper (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
  have : IsSeparated f.toNormalization := .of_comp f.toNormalization f.fromNormalization
  have : LocallyOfFiniteType f.toNormalization :=
    locallyOfFiniteType_of_comp f.toNormalization f.fromNormalization
  exact ⟨⟩

end DCAG.SteinFactorization
