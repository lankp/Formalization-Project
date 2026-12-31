/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteEssentialImage.lean and
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteFullyFaithful
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The functor on algebraic spaces given by a larger big fppf site

Let a big fppf site containing `S` be contained in a larger one.  The inverse image is a
fully faithful functor on algebraic spaces over `S`.  An algebraic space `X'` on the larger site is
in its essential image if there are schemes `U` and `R` of the smaller site and locally surjective
morphisms `U ⟶ X'` and `R ⟶ U ×[X'] U`.

## Main definitions

* `AlgebraicGeometry.changeBigSite`: the functor.

## Main results

* `AlgebraicGeometry.changeBigSite_fullyFaithful`
* `AlgebraicGeometry.mem_essentialImage_changeBigSite_of_small_presentation`

## References

* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

open Space DCAG.Groupoids

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- The functor from the algebraic spaces over `S` on a big fppf site to those on a larger one,
given by the inverse image. -/
@[stacks 04W1 "the functor"]
def changeBigSite : AlgebraicSpaces B S hS ⥤ AlgebraicSpaces B' S (largerContains h hS) :=
  ObjectProperty.lift _
    ((ObjectProperty.lift _ (ObjectProperty.ι _) fun X ↦ X.property.isSheaf :
        AlgebraicSpaces B S hS ⥤ Sheaf (overTopology .fppf B S hS) (Type u)) ⋙
      (inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
        (overTopology .fppf B' S (largerContains h hS)) ⋙ sheafToPresheaf _ (Type u))
    fun X ↦ isAlgebraicSpace_sheafPullback B B' h S hS X.obj X.property

/-- The functor `changeBigSite` is fully faithful. -/
@[stacks 04W1 "full faithfulness"]
theorem changeBigSite_fullyFaithful : Nonempty (changeBigSite B B' h S hS).FullyFaithful := by
  obtain ⟨_, _⟩ := inclusionOver_full_and_faithful_sheafPullback B B' h S hS
  let L : AlgebraicSpaces B S hS ⥤ Sheaf (overTopology .fppf B S hS) (Type u) :=
    ObjectProperty.ιOfLE fun _ hX ↦ hX.isSheaf
  have hL : L.FullyFaithful := ObjectProperty.fullyFaithfulιOfLE _
  exact ⟨Functor.FullyFaithful.ofCompFaithful (G := ObjectProperty.ι _)
    (hL.comp ((Functor.FullyFaithful.ofFullyFaithful _).comp (fullyFaithfulSheafToPresheaf _ _)))⟩

/-- Let the algebraic space `F` on the larger site have locally surjective morphisms `U ⟶ F` and
`R ⟶ U ×[F] U` from schemes of the smaller site.  Then it has a surjective étale chart that comes,
with its kernel pair, from the smaller site. -/
theorem exists_small_atlas_and_relation
    {F : (BigFppfOver B' S (largerContains h hS))ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B' S (largerContains h hS) F) (U R : BigFppfOver B S hS)
    (f : yoneda.obj ((inclusionOver h S hS).obj U) ⟶ F)
    (g : yoneda.obj ((inclusionOver h S hS).obj R) ⟶ pullback f f)
    (hf : Presheaf.IsLocallySurjective
      (BigFppfOver.topology B' S (largerContains h hS)) f)
    (hg : Presheaf.IsLocallySurjective
      (BigFppfOver.topology B' S (largerContains h hS)) g) :
    let i := inclusionOver h S hS
    ∃ (V Q : BigFppfOver B S hS) (r s : Q ⟶ V) (q : yoneda.obj (i.obj V) ⟶ F),
      IsPullback (yoneda.map (i.map r)) (yoneda.map (i.map s)) q q ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B' S (largerContains h hS)))) q ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B' S (largerContains h hS)))) q := by
  let hS' : B'.Contains S := largerContains h hS
  let J := BigFppfOver.topology B' S hS'
  have : HasBinaryProducts (BigFppfOver B' S hS') :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hfr := hF.diagonal_representable.of_diag f
  have hD := hfr.isPullback' f
  have hDsize : (hfr.pullback f).left.obj.size < B.cutoff :=
    (size_le_of_isLocallySurjective B' S hS' _
      (Presheaf.isLocallySurjective_yoneda_map_preimage_comp_iso J g hg
        hD.isoPullback.symm)).trans_lt R.left.property
  obtain ⟨V, q, hV, hqs, hqe⟩ := exists_atlas_size_le B' S hS' hF f hf
  have hW := hfr.isPullback' q
  obtain ⟨T, t, w, hwt, hT, ht⟩ := exists_bounded_fppf_lift B' S hS' (hfr.snd q)
    (Presheaf.isLocallySurjective_of_isPullback J hW.flip (hf := hf))
  have hQ := hqe.rep.isPullback' q
  have hQsize : (hqe.rep.pullback q).left.obj.size < B.cutoff :=
    (size_kernelPair_le B' S hS' hD hQ _ t (yoneda_map_comp_fac hW.w hwt) ht).trans_lt
      (max_lt hDsize (hT.trans_lt (hV.trans_lt U.left.property)))
  let V₀ : BigFppfOver B S hS :=
    Over.mk (Y := B.obj (hV.trans_lt U.left.property)) (X := B.obj hS) ⟨V.hom.hom⟩
  let Q₀ : BigFppfOver B S hS :=
    Over.mk (Y := B.obj hQsize) (X := B.obj hS) ⟨(hqe.rep.pullback q).hom.hom⟩
  let res (a : hqe.rep.pullback q ⟶ V) : Q₀ ⟶ V₀ := Over.homMk ⟨a.left.hom⟩
    (ObjectProperty.hom_ext _ (congrArg (·.hom) (Over.w a)))
  exact ⟨V₀, Q₀, res (hqe.rep.fst' q), res (hqe.rep.snd q), q, hQ, hqs, hqe⟩

/-- Let the algebraic space `X'` on the larger site have a surjective étale chart by a scheme `V` of
the smaller site whose kernel pair is a scheme `Q` of the smaller site.  Then `X'` is the inverse
image of an algebraic space on the smaller site with the same chart and kernel pair. -/
theorem exists_changeBigSite_iso_of_small_etale_atlas
    (X' : AlgebraicSpaces B' S (largerContains h hS)) (V Q : BigFppfOver B S hS)
    (r s : Q ⟶ V) (q : yoneda.obj ((inclusionOver h S hS).obj V) ⟶ X'.obj)
    (hQ : IsPullback (yoneda.map ((inclusionOver h S hS).map r))
      (yoneda.map ((inclusionOver h S hS).map s)) q q)
    (hqs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B' S (largerContains h hS))).presheaf q)
    (hqe : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B' S (largerContains h hS))).presheaf q) :
    ∃ (X : AlgebraicSpaces B S hS) (q₀ : yoneda.obj V ⟶ X.obj),
      IsPullback (yoneda.map r) (yoneda.map s) q₀ q₀ ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf q₀ ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf q₀ ∧
      Nonempty ((changeBigSite B B' h S hS).obj X ≅ X') := by
  have : IsEtaleEquivalenceRelation (relation B S hS s r) :=
    isEtaleEquivalenceRelation_relation B S hS s r
      (isEquivalenceRelation_of_isPullback B' S (largerContains h hS) q _ _ hQ)
      (hqe.property q _ _ hQ) (hqe.property q _ _ hQ.flip)
  have hF := isAlgebraicSpace_quotient B S hS s r
  have hq₀ := quotientMap_isPullback B S hS s r
  have hq₀s := quotientMap_surjective B S hS s r
  have hq₀e := quotientMap_etale B S hS s r
  obtain ⟨e⟩ := nonempty_iso_sheafPullback_of_isPullback hF X'.property r s
    (quotientMap B S hS s r) q hq₀ hQ hq₀s hq₀e hqs hqe
  exact ⟨⟨_, hF⟩, quotientMap B S hS s r, hq₀, hq₀s, hq₀e,
    ⟨ObjectProperty.isoMk _ ((sheafToPresheaf _ (Type u)).mapIso e)⟩⟩

/-- Let the algebraic space `X'` on the larger site have locally surjective morphisms `U ⟶ X'` and
`R ⟶ U ×[X'] U` from schemes of the smaller site.  Then `X'` is in the essential image of
`changeBigSite`.  See [Stacks, Tag 04W1]. -/
theorem mem_essentialImage_changeBigSite_of_small_presentation
    (X' : AlgebraicSpaces B' S (largerContains h hS)) (U R : BigFppfOver B S hS)
    (f : yoneda.obj ((inclusionOver h S hS).obj U) ⟶ X'.obj)
    (g : yoneda.obj ((inclusionOver h S hS).obj R) ⟶ pullback f f)
    (hf : Presheaf.IsLocallySurjective
      (BigFppfOver.topology B' S (largerContains h hS)) f)
    (hg : Presheaf.IsLocallySurjective
      (BigFppfOver.topology B' S (largerContains h hS)) g) :
    ∃ X : AlgebraicSpaces B S hS,
      Nonempty ((changeBigSite B B' h S hS).obj X ≅ X') := by
  obtain ⟨V, Q, r, s, q, hQ, hqs, hqe⟩ :=
    exists_small_atlas_and_relation B B' h S hS X'.property U R f g hf hg
  obtain ⟨X, -, -, -, -, hX⟩ :=
    exists_changeBigSite_iso_of_small_etale_atlas B B' h S hS X' V Q r s q hQ hqs hqe
  exact ⟨X, hX⟩

end AlgebraicGeometry
