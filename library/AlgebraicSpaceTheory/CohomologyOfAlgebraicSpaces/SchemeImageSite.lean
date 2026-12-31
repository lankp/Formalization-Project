/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/SchemeImageSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage

/-!
# Scheme-theoretic images in the big fppf site

## Main definitions

* `AlgebraicGeometry.Space.schemeImageObj`: the scheme-theoretic image of a morphism of schemes of
  the site, as an object of the site.
* `AlgebraicGeometry.Space.toSchemeImageObj`: the morphism onto it.

## Main results

* `AlgebraicGeometry.Space.isOpenImmersion_toSchemeImageObj`: an immersion that is quasi-compact or
  has a reduced source is an open immersion into its scheme-theoretic image.

## References

* [Stacks Project, Tag 01RG](https://stacks.math.columbia.edu/tag/01RG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {V T : BigFppfOver B S hS}

/-- The scheme-theoretic image of a morphism of schemes over `S` of the site, as an object of the
site. -/
def schemeImageObj (h : V ⟶ T) : BigFppfOver B S hS :=
  siteObject B S hS
    (Scheme.size_lt_of_isClosedImmersion ((BigFppfOver.toScheme B S hS).map h).imageι T.left.2)
    (((BigFppfOver.toScheme B S hS).map h).imageι ≫ B.inclusion.map T.hom)

/-- The structure morphism of the scheme-theoretic image is its inclusion followed by that of `T`.
-/
theorem schemeImageObj_hom (h : V ⟶ T) :
    B.inclusion.map (schemeImageObj B S hS h).hom =
      ((BigFppfOver.toScheme B S hS).map h).imageι ≫ B.inclusion.map T.hom :=
  rfl

/-- The morphism of a scheme of the site to its scheme-theoretic image. -/
def toSchemeImageObj (h : V ⟶ T) : V ⟶ schemeImageObj B S hS h :=
  BigFppfOver.homMk B S hS _ _ ((BigFppfOver.toScheme B S hS).map h).toImage
    (by
      rw [← Category.assoc, Scheme.Hom.toImage_imageι,
        show (BigFppfOver.toScheme B S hS).map h = B.inclusion.map h.left from rfl,
        ← Functor.map_comp, Over.w])

/-- The morphism of schemes given by `toSchemeImageObj` is the morphism to the image. -/
theorem toSchemeImageObj_toScheme (h : V ⟶ T) :
    (BigFppfOver.toScheme B S hS).map (toSchemeImageObj B S hS h) =
      ((BigFppfOver.toScheme B S hS).map h).toImage :=
  rfl

/-- An immersion that is quasi-compact or has a reduced source is an open immersion into its
scheme-theoretic image. -/
theorem isOpenImmersion_toSchemeImageObj (h : V ⟶ T)
    (himm : _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map h))
    (hq : QuasiCompact ((BigFppfOver.toScheme B S hS).map h) ∨
      IsReduced ((BigFppfOver.toScheme B S hS).obj V)) :
    _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (toSchemeImageObj B S hS h)) := by
  rw [toSchemeImageObj_toScheme]
  have _ := himm
  exact isOpenImmersion_toImage ((BigFppfOver.toScheme B S hS).map h) hq

end AlgebraicGeometry.Space

end
