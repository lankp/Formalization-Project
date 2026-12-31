/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/ProjectiveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.MoreOnAlgebra.KFlat.Flat

/-!
# The cochain complex of a projective resolution is K-flat

A projective resolution of a module over a commutative ring, as a cochain complex in nonpositive
degrees, is K-flat.

## Main results

* `CochainComplex.KFlat.kFlat_projectiveResolution`: the cochain complex of a projective
  resolution of a module is K-flat.

## References

* [Stacks Project, Tag 064K](https://stacks.math.columbia.edu/tag/064K)
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex.KFlat

universe u v

/-- The cochain complex of a projective resolution is K-flat. -/
theorem kFlat_projectiveResolution {R : Type u} [CommRing R]
    {X : ModuleCat.{max u v} R} (Q : ProjectiveResolution X) : Q.cochainComplex.KFlat := by
  have : ∀ n : ℤ, Module.Flat R (Q.cochainComplex.X n) := fun n ↦ by
    have : Module.Projective R (Q.cochainComplex.X n) :=
      ModuleCat.projective_of_module_projective _
    infer_instance
  exact CochainComplex.KFlat.kFlat_of_flat Q.cochainComplex 0

end CochainComplex.KFlat
