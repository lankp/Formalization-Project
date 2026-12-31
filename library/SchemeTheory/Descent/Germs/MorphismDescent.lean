/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/MorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Morphisms out of the target of a faithfully flat morphism

## Main results

* `AlgebraicGeometry.eq_of_comp_eq_of_surjective_of_flat`: a surjective flat morphism of schemes is
  an epimorphism.
* `AlgebraicGeometry.exists_desc_of_surjective_flat_quasiCompact'`: let `p : X' ⟶ X` be surjective,
  flat and quasi-compact.  A morphism out of `X'` whose restrictions along the two projections of
  `X' ×_X X'` are equal factors through `p`.

## References

* [Stacks Project, Tag 023Q](https://stacks.math.columbia.edu/tag/023Q)
* [Stacks Project, Tag 02VW](https://stacks.math.columbia.edu/tag/02VW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {S T : Scheme.{u}}

/-- A surjective flat morphism of schemes is an epimorphism: two morphisms out of its target
which agree after precomposition with it are equal. -/
theorem eq_of_comp_eq_of_surjective_of_flat {X Y Z : Scheme.{u}} (p : X ⟶ Y)
    [Flat p] [Surjective p] {ψ ψ' : Y ⟶ Z} (h : p ≫ ψ = p ≫ ψ') : ψ = ψ' :=
  have : Epi p := Flat.epi_of_flat_of_surjective p
  (cancel_epi p).1 h

/-- If `p : X' ⟶ X` is surjective, flat and quasi-compact and `g : X' ⟶ Z` has equal
restrictions along the two projections of `X' ×_X X'`, then `g` factors through `p`. -/
theorem exists_desc_of_surjective_flat_quasiCompact' {X' X Z : Scheme.{u}} (p : X' ⟶ X)
    [Flat p] [Surjective p] [QuasiCompact p] (g : X' ⟶ Z)
    (hg : pullback.fst p p ≫ g = pullback.snd p p ≫ g) :
    ∃ ψ : X ⟶ Z, p ≫ ψ = g :=
  have : IsRegularEpi p := (isRegularEpi_iff_effectiveEpi p).mpr inferInstance
  IsRegularEpi.exists_of_isKernelPair p (IsKernelPair.of_hasPullback p) g hg

end AlgebraicGeometry

end
