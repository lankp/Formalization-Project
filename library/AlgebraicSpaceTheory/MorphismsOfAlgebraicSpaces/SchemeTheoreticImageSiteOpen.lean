/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticImageSiteOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage

/-!
# Scheme-theoretic images of morphisms with the same range

## Main results

* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_congr_range`: the scheme-theoretic image
  depends only on the range.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The scheme-theoretic image of a morphism depends only on its range. -/
lemma schemeTheoreticImageSubfunctor_congr_range
    {X X' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : X' ⟶ Y)
    (hY : IsAlgebraicSpace B S hS Y) (h : Subfunctor.range f = Subfunctor.range g) :
    schemeTheoreticImageSubfunctor B S hS f = schemeTheoreticImageSubfunctor B S hS g :=
  le_antisymm
    (schemeTheoreticImageSubfunctor_le B S hS f
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS g hY)
      (h.trans_le (range_le_schemeTheoreticImageSubfunctor B S hS g)))
    (schemeTheoreticImageSubfunctor_le B S hS g
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hY)
      (h.symm.trans_le (range_le_schemeTheoreticImageSubfunctor B S hS f)))

end Space

end AlgebraicGeometry

end
