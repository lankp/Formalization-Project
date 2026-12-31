/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteEssentialImage

/-!
# The inverse image of a scheme on a larger big fppf site

## Main definitions

* `AlgebraicGeometry.changeBigSiteObjYonedaIso`: the inverse image of the algebraic space `h_T` is
  `h_T`.

## References

* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- For a scheme `T` of the smaller site, the inverse image of `h_T` on the larger site is `h_T`. -/
@[stacks 03FP "part (1)"]
def changeBigSiteObjYonedaIso (T : BigFppfOver B S hS) :
    yoneda.obj ((inclusionOver h S hS).obj T) ≅
      ((changeBigSite B B' h S hS).obj ((schemeSpaceFunctor B S hS).obj T)).obj :=
  (sheafToPresheaf _ (Type u)).mapIso ((yonedaSheafPullbackIso (inclusionOver h S hS)
    (overTopology .fppf B S hS) (overTopology .fppf B' S (largerContains h hS))).symm.app T)

end AlgebraicGeometry
