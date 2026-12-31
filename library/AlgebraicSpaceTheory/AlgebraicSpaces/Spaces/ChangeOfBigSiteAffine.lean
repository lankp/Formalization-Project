/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteEssentialImage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteSmoothEtale
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteGroupoid
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteSections
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineOverFromAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleIsoCongr

/-!
# Affine morphisms of algebraic spaces on a larger big fppf site

An affine scheme that is étale over the inverse image of an algebraic space `X` belongs to
the smaller site, so it is étale over `X`.

## Main results

* `AlgebraicGeometry.Space.isAffineHom_changeBigSite_map`: the inverse image of an affine morphism
  is affine.

## References

* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- An affine scheme that is étale over the inverse image of an algebraic space on a larger big fppf
site belongs to the smaller site. -/
theorem size_lt_cutoff_of_isAffineChart_changeBigSite
    (V : SmallEtale B' S (largerContains h hS) ((changeBigSite B B' h S hS).obj X).obj)
    (hV : IsAffine ((BigFppfOver.toScheme B' S (largerContains h hS)).obj V.obj.left)) :
    ((BigFppfOver.toScheme B' S (largerContains h hS)).obj V.obj.left).size < B.cutoff := by
  let K' := BigFppfOver.toScheme B' S (largerContains h hS)
  obtain ⟨U₀, q, hqs, hqe⟩ := X.property.exists_atlas
  have hψ := presheaf_surjective_and_etale_sheafPullbackChart (h := h) X.property hqs hqe
  have hpb := hψ.2.rep.isPullback' V.obj.hom
  have : Etale (K'.map (hψ.2.rep.snd V.obj.hom)) := hψ.2.property V.obj.hom _ _ hpb
  have hs : Surjective (K'.map (hψ.2.rep.snd V.obj.hom)) := hψ.1.property V.obj.hom _ _ hpb
  have : Etale (K'.map (hψ.2.rep.fst' V.obj.hom)) := V.property.property _ _ _ hpb.flip
  have : CompactSpace (K'.obj V.obj.left) := inferInstance
  let E : FppfCovering.{u} (K'.obj V.obj.left) :=
    { ι := PUnit
      X _ := K'.obj (hψ.2.rep.pullback V.obj.hom)
      f _ := K'.map (hψ.2.rep.snd V.obj.hom)
      flat _ := inferInstance
      lfp _ := inferInstance
      jointly_surjective t := ⟨PUnit.unit, hs.surj t⟩ }
  exact (size_le_of_compact_of_fppf_factorsThrough (K'.map (hψ.2.rep.fst' V.obj.hom))
    (K'.map (hψ.2.rep.snd V.obj.hom)) E (fun _ ↦ 𝟙 _) (fun _ ↦ Category.id_comp _)).trans_lt
      U₀.left.property

/-- The inverse image of an affine morphism of algebraic spaces over `S` on a larger big fppf site
is affine. -/
theorem isAffineHom_changeBigSite_map {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsAffineHom B S hS f.hom) :
    IsAffineHom B' S (largerContains h hS) ((changeBigSite B B' h S hS).map f).hom := by
  refine isAffineHom_of_affineChart B' S (largerContains h hS)
    ((changeBigSite B B' h S hS).obj Y).property _ fun V hV ↦ ?_
  let T : BigFppfOver B S hS := siteObject B S hS
    (size_lt_cutoff_of_isAffineChart_changeBigSite B B' h S hS X V hV)
    (B'.inclusion.map V.obj.left.hom)
  obtain ⟨g, hg⟩ := exists_sheafPullbackChart_eq (h := h) X.property (U := T) V.obj.hom
  obtain ⟨W, p, q, hpb⟩ := hf ⟨T, hV⟩ g
  exact ⟨⟨(inclusionOver h S hS).obj W.obj, W.property⟩, sheafPullbackChart Y.property p,
    (inclusionOver h S hS).map q,
    hg ▸ isPullback_sheafPullbackChart_map Y.property X.property hpb⟩

end AlgebraicGeometry.Space
