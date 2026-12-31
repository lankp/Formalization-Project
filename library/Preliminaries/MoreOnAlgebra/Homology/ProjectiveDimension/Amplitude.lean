/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension/Amplitude.lean
StacksFrontier/Homology/Perfect/ProjectiveAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Module.Projective
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Projective amplitude in the derived category of modules

## Main definitions

* `DCAG.ProjectiveDimension.HasProjectiveAmplitude`: an object of `D(R)` is represented by a complex
  of projective modules in the degrees `[a, b]`.

## References

* [Stacks Project, Tag 0A5N](https://stacks.math.columbia.edu/tag/0A5N)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.ProjectiveDimension

universe w v u

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- An object of `D(R)` has *projective amplitude in `[a, b]`* if it is represented by a complex of
projective modules that is zero outside the degrees `[a, b]`. -/
@[stacks 0A5N "projective amplitude", sga "6 I 4.12.1" "special case"]
def HasProjectiveAmplitude (K : DerivedCategory (ModuleCat.{v} R)) (a b : ℤ) : Prop :=
  ∃ P : CochainComplex (ModuleCat.{v} R) ℤ,
    Nonempty (DerivedCategory.Q.obj P ≅ K) ∧
      (∀ i : ℤ, Module.Projective R (P.X i)) ∧ P.IsStrictlyGE a ∧ P.IsStrictlyLE b

end DCAG.ProjectiveDimension
