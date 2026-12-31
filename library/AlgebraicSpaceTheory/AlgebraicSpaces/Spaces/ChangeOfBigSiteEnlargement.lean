/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteEnlargement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteSmoothEtale
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteGroupoid
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteSections
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import SchemeTheory.TopologiesOnSchemes.Fppf.EnlargementAboveCardinal

/-!
# Properties of algebraic spaces on a larger big fppf site

## Main results

* `AlgebraicGeometry.BigFppfSite.exists_isContained_lt_cof`: every big fppf site is contained in one
  whose cutoff has a cofinality above a given cardinal.
* `AlgebraicGeometry.Space.isQuasiCompactSpace_changeBigSite_obj`,
  `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_changeBigSite_obj`: the inverse image
  preserves quasi-compact and quasi-separated algebraic spaces.
* `AlgebraicGeometry.isRepresentable_of_isRepresentable_changeBigSite`: the inverse image reflects
  schemes.

## References

* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
* [Stacks Project, Tag 07S4](https://stacks.math.columbia.edu/tag/07S4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- Every big fppf site is contained in one whose cutoff has cofinality greater than `lam`. -/
theorem BigFppfSite.exists_isContained_lt_cof (B : BigFppfSite.{u}) (lam : Cardinal.{u}) :
    ∃ (C : BigFppfSite.{u}) (_ : IsContained (τ := .fppf) B C), lam < C.cutoff.ord.cof := by
  obtain ⟨C, hcut, hcov, hlam⟩ := exists_bigFppfSite_le_of_lt_cof B lam
  exact ⟨C, isContained_of_le hcut hcov, hlam⟩

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- Let `q : h_U ⟶ X` be a surjective étale chart of an algebraic space over `S` with kernel pair
`R`.  Then the inverse image of `X` has a surjective étale chart by `U` with kernel pair `R`. -/
theorem changeBigSite_atlas (X : AlgebraicSpaces B S hS) {U : BigFppfOver B S hS}
    (q : yoneda.obj U ⟶ X.obj)
    (hqs : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqe : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    ∃ (R : BigFppfOver B S hS) (s t : R ⟶ U)
      (q' : yoneda.obj ((inclusionOver h S hS).obj U) ⟶ ((changeBigSite B B' h S hS).obj X).obj),
      (MorphismProperty.inverseImage (@Surjective.{u})
        (BigFppfOver.toScheme B' S (largerContains h hS))).presheaf q' ∧
      (MorphismProperty.inverseImage (@Etale.{u})
        (BigFppfOver.toScheme B' S (largerContains h hS))).presheaf q' ∧
      IsPullback (yoneda.map ((inclusionOver h S hS).map s))
        (yoneda.map ((inclusionOver h S hS).map t)) q' q' ∧
      IsPullback (yoneda.map s) (yoneda.map t) q q := by
  have hR := hqe.rep.isPullback' q
  have hq := presheaf_surjective_and_etale_sheafPullbackChart (h := h) X.property hqs hqe
  exact ⟨_, _, _, _, hq.1, hq.2, isPullback_sheafPullbackChart X.property hR, hR⟩

/-- The inverse image of a quasi-compact algebraic space over `S` is quasi-compact. -/
theorem Space.isQuasiCompactSpace_changeBigSite_obj {X : AlgebraicSpaces B S hS}
    (hX : Space.IsQuasiCompactSpace B S hS X.obj) :
    Space.IsQuasiCompactSpace B' S (largerContains h hS)
      ((changeBigSite B B' h S hS).obj X).obj := by
  obtain ⟨U, q, hU, hqs, hqe⟩ := hX
  obtain ⟨R, s, t, q', hqs', hqe', -, -⟩ := changeBigSite_atlas B B' h S hS X q hqs
    ((Space.isEtale_iff_presheaf_of_yoneda B S hS q).1 hqe)
  exact ⟨(inclusionOver h S hS).obj U, q', hU, hqs',
    (Space.isEtale_iff_presheaf_of_yoneda B' S (largerContains h hS) q').2 hqe'⟩

/-- The inverse image of a quasi-compact and quasi-separated algebraic space is quasi-separated. -/
theorem Space.isAbsolutelyQuasiSeparated_changeBigSite_obj
    {X : AlgebraicSpaces B S hS} (hqc : Space.IsQuasiCompactSpace B S hS X.obj)
    (hqs : Space.IsAbsolutelyQuasiSeparated B S hS X.obj) :
    Space.IsAbsolutelyQuasiSeparated B' S (largerContains h hS)
      ((changeBigSite B B' h S hS).obj X).obj := by
  obtain ⟨U, q, hU, hqsurj, hqe⟩ :=
    (Space.isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.obj
      X.property).1 hqc
  obtain ⟨R, s, t, q', hqs', hqe', hker', hker⟩ := changeBigSite_atlas B B' h S hS X q hqsurj
    ((Space.isEtale_iff_presheaf_of_yoneda B S hS q).1 hqe)
  have hUc : CompactSpace ((BigFppfOver.toScheme B S hS).obj U) := inferInstance
  have hRc : CompactSpace ((BigFppfOver.toScheme B S hS).obj R) :=
    Space.compactSpace_of_isAbsolutelyQuasiSeparated B S hS hqs hker hUc hUc
  have hUqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) := inferInstance
  exact Space.isAbsolutelyQuasiSeparated_of_etaleAtlas_quasiCompact_projection B' S
    (largerContains h hS) ((changeBigSite B B' h S hS).obj X).property
    hqs' hqe' (@QuasiSeparated.of_quasiSeparatedSpace _ _ _ hUqs) hker'
    (quasiCompact_of_compactSpace_of_isAffine _ hU hRc)

/-- If the inverse image of an algebraic space over `S` on a larger big fppf site is a scheme, then
the space is a scheme of the smaller site. -/
theorem isRepresentable_of_isRepresentable_changeBigSite (X : AlgebraicSpaces B S hS)
    (hX : ((changeBigSite B B' h S hS).obj X).obj.IsRepresentable) : X.obj.IsRepresentable := by
  let Y := ((changeBigSite B B' h S hS).obj X).obj
  let eY : yoneda.obj Y.reprX ≅ Y := Y.reprW
  obtain ⟨U, q, hqs, hqe⟩ := X.property.exists_atlas
  have hsize : Y.reprX.left.obj.size < B.cutoff :=
    (Space.size_le_of_isLocallySurjective B' S (largerContains h hS) _
      (Presheaf.isLocallySurjective_yoneda_map_preimage_comp_iso _ _
        (isLocallySurjective_sheafPullbackChart X.property hqs hqe) eY.symm)).trans_lt
      U.left.property
  let T : BigFppfOver B S hS :=
    Over.mk (Y := (⟨Y.reprX.left.obj, hsize⟩ : B.Schemes)) (ObjectProperty.homMk Y.reprX.hom.hom)
  let eT : (inclusionOver h S hS).obj T ≅ Y.reprX := Over.isoMk (Iso.refl _) rfl
  let e : (changeBigSite B B' h S hS).obj ((schemeSpaceFunctor B S hS).obj T) ≅
      (changeBigSite B B' h S hS).obj X :=
    ObjectProperty.isoMk _ ((changeBigSiteObjYonedaIso B B' h S hS T).symm ≪≫
      yoneda.mapIso eT ≪≫ eY)
  let e' := (changeBigSite_fullyFaithful B B' h S hS).some.preimageIso e
  exact Functor.IsRepresentable.mk'
    ((ObjectProperty.ι (fun F ↦ IsAlgebraicSpace B S hS F)).mapIso e')

end AlgebraicGeometry
