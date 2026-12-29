/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiCompactSchemeTheoreticDensity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.OpenSubspaceCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.Density
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Scheme-theoretic density of a quasi-compact open subspace

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B` and let
`U ⊆ X` be an open subspace whose inclusion is quasi-compact. Then `U` is scheme-theoretically
dense in `X` if and only if its scheme-theoretic closure is all of `X`, and scheme-theoretic
density of such an open subspace is preserved under inverse image along flat morphisms.

## Main results

* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_comp_of_epi`: precomposing a morphism
  of presheaves with an epimorphism does not change its scheme-theoretic image.

## References

* [Stacks Project, Tag 0834](https://stacks.math.columbia.edu/tag/0834)
* [Stacks Project, Tag 0835](https://stacks.math.columbia.edu/tag/0835)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
* [Stacks Project, Tag 089D](https://stacks.math.columbia.edu/tag/089D)
* [Stacks Project, Tag 089E](https://stacks.math.columbia.edu/tag/089E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Precomposing with an epimorphism does not change the range of a morphism of presheaves of
types. -/
private theorem range_comp_eq_range_of_epi {C : Type*} [Category C] {F G H : C ⥤ Type u}
    (e : F ⟶ G) [Epi e] (f : G ⟶ H) :
    Subfunctor.range (e ≫ f) = Subfunctor.range f := by
  rw [Subfunctor.range_comp, Subfunctor.range_eq_top, Subfunctor.image_top]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
private instance (priority := high) hasPullback_presheaf_quasiCompactSchemeTheoreticDensity
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

section QuasiCompactDensity

variable {W X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The scheme-theoretic image of a morphism is unchanged by precomposition with an
epimorphism. -/
theorem schemeTheoreticImageSubfunctor_comp_of_epi (e : W ⟶ X) [Epi e] (f : X ⟶ Y) :
    schemeTheoreticImageSubfunctor B S hS (e ≫ f) =
      schemeTheoreticImageSubfunctor B S hS f := by
  unfold schemeTheoreticImageSubfunctor
  rw [range_comp_eq_range_of_epi e f]

end QuasiCompactDensity

end AlgebraicGeometry.Space

end
