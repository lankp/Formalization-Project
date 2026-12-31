/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSite/SmallAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteEssentialImage
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Algebraic spaces with a chart in the smaller big fppf site

## Main results

* `AlgebraicGeometry.Space.mem_essentialImage_changeBigSite_of_etale_surjective`: an algebraic space
  on the larger site with a surjective étale chart in the smaller one comes from the smaller site.

## References

* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- If an algebraic space `X'` over `S` on the larger big fppf site has a surjective étale chart by
a scheme of the smaller site, then it is the inverse image of an algebraic space on the smaller
site. -/
theorem mem_essentialImage_changeBigSite_of_etale_surjective
    (X' : AlgebraicSpaces B' S (largerContains h hS)) (U : BigFppfOver B S hS)
    (f : yoneda.obj ((inclusionOver h S hS).obj U) ⟶ X'.obj)
    (hfs : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B' S (largerContains h hS))) f)
    (hfe : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B' S (largerContains h hS))) f) :
    ∃ X : AlgebraicSpaces B S hS, Nonempty ((changeBigSite B B' h S hS).obj X ≅ X') := by
  let hS' : B'.Contains S := largerContains h hS
  let T := BigFppfOver.toScheme B' S hS'
  let U' : BigFppfOver B' S hS' := (inclusionOver h S hS).obj U
  let K := hfe.rep.pullback f
  have hprod : (T.obj (U' ⨯ U')).size < B.cutoff :=
    (Scheme.size_congr ((Over.isPullback_of_binaryFan_isLimit _
      (prodIsProd U' U')).map B'.inclusion).isoPullback).trans_lt
      (Scheme.size_pullback_lt _ _ U.left.property U.left.property)
  have hK : (T.obj K).size < B.cutoff :=
    (@Scheme.size_le_of_mono _ _ (T.map (kernelPairToProd B' S hS' hfe.rep))
      (locallyOfFiniteType_and_mono_toScheme_kernelPairToProd B' S hS' f hfe).2).trans_lt
      (Scheme.max_two_pow_mk_size_lt_of_isStrongPrelimit B.cutoff_isStrongPrelimit hprod)
  let R : BigFppfOver B S hS := Over.mk (Y := B.obj hK) (X := B.obj hS) ⟨K.hom.hom⟩
  let e : yoneda.obj ((inclusionOver h S hS).obj R) ≅ pullback f f :=
    (hfe.rep.isPullback' f).isoPullback
  exact mem_essentialImage_changeBigSite_of_small_presentation B B' h S hS X' U R f e.hom
    (isLocallySurjective_of_surjective_etale B' S hS' f hfs hfe)
    (Presheaf.isLocallySurjective_of_iso _ e.hom)

end AlgebraicGeometry.Space
