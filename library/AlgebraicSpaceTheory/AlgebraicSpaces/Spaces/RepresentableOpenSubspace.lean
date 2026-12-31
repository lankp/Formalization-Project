/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentableOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The image of a scheme in a presheaf under an open immersion

Let `g : h_T ⟶ F` be a representable open immersion of presheaves on the big fppf site of
`S`.  Its image is isomorphic to `h_T` and is an open subspace of `F`.

## Main results

* `AlgebraicGeometry.Space.isOpenSubspace_range_of_isOpenImmersion`
* `AlgebraicGeometry.Space.isRepresentable_range_of_isOpenImmersion`

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (T : BigFppfOver B S hS) (g : yoneda.obj T ⟶ F)

/-- The isomorphism of `h_T` with the image of an open immersion `h_T ⟶ F`. -/
noncomputable def rangeIsoOfIsOpenImmersion (hg : IsOpenImmersion B S hS g) :
    yoneda.obj T ≅ (Subfunctor.range g).toFunctor :=
  have _ : Mono g := mono_of_presheaf_isOpenImmersion hg
  asIso (Subfunctor.toRange g)

/-- The image of an open immersion `h_T ⟶ F` is representable. -/
theorem isRepresentable_range_of_isOpenImmersion (hg : IsOpenImmersion B S hS g) :
    (Subfunctor.range g).toFunctor.IsRepresentable :=
  isRepresentable_of_natIso _ (rangeIsoOfIsOpenImmersion T g hg)

/-- The image of an open immersion `h_T ⟶ F` is an open subspace of `F`. -/
theorem isOpenSubspace_range_of_isOpenImmersion (hg : IsOpenImmersion B S hS g) :
    IsOpenSubspace B S hS (Subfunctor.range g) := by
  let e := rangeIsoOfIsOpenImmersion T g hg
  have hfac : e.inv ≫ g = (Subfunctor.range g).ι :=
    (Iso.inv_comp_eq e).2 (Subfunctor.toRange_ι g).symm
  refine ⟨isAlgebraicSpace_of_iso B S hS e.symm (isAlgebraicSpace_yoneda B S hS T), ?_⟩
  exact hfac ▸ MorphismProperty.RespectsIso.precomp
    ((@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}).inverseImage
      (BigFppfOver.toScheme B S hS)).presheaf e.inv g hg

end AlgebraicGeometry.Space
