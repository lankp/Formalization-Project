/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticDensity/OpenSubspaceCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SchemeImageDominant
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMapDomainOfDefinition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RepresentedClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparatedEqualizer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import Preliminaries.SitesAndSheaves.LocallySurjectiveSubfunctor
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Topology.Constructible
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSections05ID
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSectionsFlatAtPoint
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeStratification
public import SchemeTheory.MorphismsOfSchemes.Closure.DenseOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.DenseOpen
public import SchemeTheory.Schemes.Modules.TildeExactness

/-!
# Open subspaces of an algebraic space and their étale scheme charts

For an open subspace `U ⊆ X` and a scheme chart `V ⟶ X`, the inverse image of `U` in `V` is
represented by an open immersion of schemes.  This file relates properties of `U` to properties of
these open immersions.

## Main definitions

* `AlgebraicGeometry.Space.preimageIso`: the representation of the inverse image of `U` in `V`.

## Main results

* `AlgebraicGeometry.Space.subfunctor_eq_top_of_isSurjective_isEtale_preimage`: a subsheaf of `X` is
  everything if its inverse image in a surjective étale chart is.
* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_preimage_eq_top_iff`: the scheme-theoretic
  closure of `U ×_X V` in `V` is everything if and only if the open immersion which represents
  `U ×_X V` is scheme-theoretically dominant.
* `AlgebraicGeometry.Space.forall_mono_c_iff_forall_isSchemeTheoreticallyDominant`: dominance over
  every étale chart in terms of the structure sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry

/-! ### Open immersions of schemes -/

section Schemes

/-- Scheme-theoretic dominance of an open immersion only depends on its image. -/
lemma isSchemeTheoreticallyDominant_of_opensRange_eq {A A' Y : Scheme.{u}} (j : A ⟶ Y)
    (k : A' ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k] (h : j.opensRange = k.opensRange)
    (hj : IsSchemeTheoreticallyDominant j) : IsSchemeTheoreticallyDominant k := by
  have hrange : Set.range ⇑j = Set.range ⇑k := congrArg SetLike.coe h
  let e := IsOpenImmersion.isoOfRangeEq j k hrange
  have he : e.hom ≫ k = j := IsOpenImmersion.isoOfRangeEq_hom_fac j k hrange
  have h' : IsSchemeTheoreticallyDominant (e.inv ≫ e.hom ≫ k) := by
    rw [he]
    infer_instance
  simpa using h'

/-- An open subscheme is contained in a second one as soon as the inverse image of the second
along the inclusion of the first is everything. -/
private lemma le_of_ι_preimage_eq_top {X : Scheme.{u}} (W W' : X.Opens)
    (h : W.ι ⁻¹ᵁ W' = ⊤) : W ≤ W' := by
  intro x hx
  obtain ⟨z, rfl⟩ : x ∈ Set.range W.ι := by simpa using hx
  change z ∈ W.ι ⁻¹ᵁ W'
  rw [h]
  exact Set.mem_univ z

end Schemes

/-! ### Open subfunctors of a representable presheaf, and their images in the site -/

section Site

/-- Membership in a subfunctor of a representable presheaf which is itself represented by a
morphism of the site is factorization through that morphism. -/
private lemma mem_iff_factors {C : Type*} [Category C] {V R T : C}
    (A : Subfunctor (yoneda.obj V)) (e : yoneda.obj R ≅ A.toFunctor) (j : R ⟶ V)
    (he : e.hom ≫ A.ι = yoneda.map j) (g : T ⟶ V) :
    g ∈ A.obj (op T) ↔ ∃ k : T ⟶ R, k ≫ j = g := by
  have hA : Subfunctor.range (yoneda.map j) = A := by
    rw [← he, Subfunctor.range_comp, Subfunctor.range_eq_top, Subfunctor.image_top,
      Subfunctor.range_ι]
  exact hA ▸ (Iff.rfl : g ∈ (Subfunctor.range (yoneda.map j)).obj (op T) ↔ _)

/-- A morphism of schemes factors through an open immersion exactly when its set-theoretic
image lies in the image of that open immersion. -/
private lemma schemeMap_factors_openImmersion_iff {T R V : Scheme.{u}} (j : R ⟶ V)
    [IsOpenImmersion j] (g : T ⟶ V) :
    (∃ k : T ⟶ R, k ≫ j = g) ↔ g ⁻¹ᵁ j.opensRange = ⊤ := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [Scheme.Hom.comp_preimage]
    simp
  · intro h
    let k₀ : T ⟶ j.opensRange.toScheme :=
      T.topIso.inv ≫ g.resLE j.opensRange ⊤ (by rw [h])
    refine ⟨k₀ ≫ j.isoOpensRange.inv, ?_⟩
    dsimp [k₀]
    rw [Category.assoc, j.isoOpensRange_inv_comp]
    simp [Scheme.Hom.resLE_comp_ι]

end Site

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Site

/-- A morphism `g` of the site factors through an open immersion `j` exactly when the image of the
scheme `T` lies in the open subscheme which `j` cuts out. -/
lemma siteMap_factors_openImmersion_iff (T R V : BigFppfOver B S hS) (j : R ⟶ V)
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j)] (g : T ⟶ V) :
    (∃ k : T ⟶ R, k ≫ j = g) ↔
      ((BigFppfOver.toScheme B S hS).map g) ⁻¹ᵁ
        ((BigFppfOver.toScheme B S hS).map j).opensRange = ⊤ := by
  rw [← schemeMap_factors_openImmersion_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(BigFppfOver.toScheme B S hS).map k, by rw [← Functor.map_comp, hk]⟩,
    fun ⟨k, hk⟩ ↦ ⟨BigFppfOver.homOfCompEq B S hS k ?_, ?_⟩⟩
  · rw [← BigFppfOver.toScheme_map_comp_hom j, ← Category.assoc, hk,
      BigFppfOver.toScheme_map_comp_hom]
  · refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [Functor.map_comp, BigFppfOver.toScheme_map_homOfCompEq, hk]

/-- The open subscheme which an open immersion `j` of the site cuts out is determined by the
morphisms of the site which factor through `j`: it is `W'` if these are the morphisms with image in
`W'`. -/
lemma opensRange_eq_of_factors_iff {V R : BigFppfOver B S hS} (j : R ⟶ V)
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j)]
    (W' : ((BigFppfOver.toScheme B S hS).obj V).Opens)
    (h : ∀ (Q : BigFppfOver B S hS) (k : Q ⟶ V),
      (∃ l : Q ⟶ R, l ≫ j = k) ↔ ((BigFppfOver.toScheme B S hS).map k) ⁻¹ᵁ W' = ⊤) :
    ((BigFppfOver.toScheme B S hS).map j).opensRange = W' := by
  have key : ∀ (W : ((BigFppfOver.toScheme B S hS).obj V).Opens),
      ((BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS V W)) ⁻¹ᵁ W = ⊤ := by
    intro W
    rw [map_openSiteObjectHom]
    exact W.ι_preimage_self
  refine le_antisymm (le_of_ι_preimage_eq_top _ _ ?_) (le_of_ι_preimage_eq_top _ _ ?_)
  · have hfac := (siteMap_factors_openImmersion_iff B S hS
      (openSiteObject B S hS V ((BigFppfOver.toScheme B S hS).map j).opensRange) R V j
      (openSiteObjectHom B S hS V _)).mpr (key _)
    have := (h _ (openSiteObjectHom B S hS V _)).1 hfac
    rwa [map_openSiteObjectHom] at this
  · have hfac := (h (openSiteObject B S hS V W') (openSiteObjectHom B S hS V W')).2 (key W')
    have := (siteMap_factors_openImmersion_iff B S hS (openSiteObject B S hS V W') R V j
      (openSiteObjectHom B S hS V W')).mp hfac
    rwa [map_openSiteObjectHom] at this

/-! ### The chart of the inverse image of an open subspace -/

/-- For a representable inclusion of an open subspace `U ⊆ X` and a scheme chart `φ : V ⟶ X`, the
inverse image `U ×_X V` is represented by the object `hrep.pullback φ` of the site. -/
noncomputable def preimageIso {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : Subfunctor X)
    (hrep : yoneda.relativelyRepresentable U.ι) {V : BigFppfOver B S hS}
    (φ : yoneda.obj V ⟶ X) :
    yoneda.obj (hrep.pullback φ) ≅ (U.preimage φ).toFunctor :=
  (hrep.isPullback φ).flip.isoIsPullback _ _ (Subfunctor.isPullback_preimage φ U).flip

/-- The representation `AlgebraicGeometry.Space.preimageIso` of the inverse image of an open
subspace is compatible with the inclusions into the chart. -/
lemma preimageIso_hom_ι {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : Subfunctor X)
    (hrep : yoneda.relativelyRepresentable U.ι) {V : BigFppfOver B S hS}
    (φ : yoneda.obj V ⟶ X) :
    (preimageIso B S hS U hrep φ).hom ≫ (U.preimage φ).ι = yoneda.map (hrep.snd φ) :=
  (hrep.isPullback φ).flip.isoIsPullback_hom_fst _ _ (Subfunctor.isPullback_preimage φ U).flip

/-- A morphism of the site lies in the inverse image of an open subspace along a scheme chart
exactly when it factors through the representing morphism of that inverse image. -/
lemma mem_preimage_iff_factors {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : Subfunctor X)
    (hrep : yoneda.relativelyRepresentable U.ι) {V : BigFppfOver B S hS}
    (φ : yoneda.obj V ⟶ X) (Q : BigFppfOver B S hS) (k : Q ⟶ V) :
    k ∈ (U.preimage φ).obj (op Q) ↔ ∃ l : Q ⟶ hrep.pullback φ, l ≫ hrep.snd φ = k :=
  mem_iff_factors (U.preimage φ) (preimageIso B S hS U hrep φ) (hrep.snd φ)
    (preimageIso_hom_ι B S hS U hrep φ) k

/-- The morphism of schemes representing the inverse image of an open subspace along a scheme
chart is an open immersion. -/
lemma isOpenImmersion_snd {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor X}
    (hU : IsOpenImmersion B S hS U.ι) {V : BigFppfOver B S hS} (φ : yoneda.obj V ⟶ X) :
    AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hU.rep.snd φ)) :=
  hU.property_snd φ

/-- An open subscheme of an étale scheme chart of `X`, as an étale scheme chart of `X`. -/
private noncomputable abbrev chartOpenRestriction {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (V : SmallEtale B S hS X)
    (W : ((BigFppfOver.toScheme B S hS).obj V.1.left).Opens) : SmallEtale B S hS X :=
  ⟨CostructuredArrow.mk (yoneda.map (openSiteObjectHom B S hS V.1.left W) ≫ V.1.hom),
    MorphismProperty.comp_mem _ _ _ ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@Etale.{u}) _).2 (inferInstanceAs (Etale W.ι))) V.2⟩

/-- **The inverse image of an open subspace is compatible with restriction of the chart.** For an
open subspace `U ⊆ X`, an étale scheme chart `V` of `X` and an open subscheme `W` of `V`, the open
subscheme of `W` which represents `U ×_X W` is the inverse image of the one of `V` which represents
`U ×_X V`. -/
private lemma opensRange_snd_chartOpenRestriction {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : Subfunctor X} (hU : IsOpenImmersion B S hS U.ι) (V : SmallEtale B S hS X)
    (W : ((BigFppfOver.toScheme B S hS).obj V.1.left).Opens)
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map
      (hU.rep.snd (chartOpenRestriction B S hS V W).1.hom))]
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map
      (hU.rep.snd V.1.hom))] :
    ((BigFppfOver.toScheme B S hS).map
        (hU.rep.snd (chartOpenRestriction B S hS V W).1.hom)).opensRange =
      (W.ι ⁻¹ᵁ ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom)).opensRange).ι.opensRange
        := by
  rw [Scheme.Opens.opensRange_ι]
  refine opensRange_eq_of_factors_iff B S hS
    (hU.rep.snd (chartOpenRestriction B S hS V W).1.hom) _ fun Q k ↦ ?_
  have h1 : k ∈ (U.preimage (chartOpenRestriction B S hS V W).1.hom).obj (op Q) ↔
      (k ≫ openSiteObjectHom B S hS V.1.left W) ∈ (U.preimage V.1.hom).obj (op Q) := Iff.rfl
  have h4 : ((BigFppfOver.toScheme B S hS).map
        (k ≫ openSiteObjectHom B S hS V.1.left W)) ⁻¹ᵁ
        ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom)).opensRange =
      ((BigFppfOver.toScheme B S hS).map k) ⁻¹ᵁ (W.ι ⁻¹ᵁ
        ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom)).opensRange) := by
    rw [(BigFppfOver.toScheme B S hS).map_comp, Scheme.Hom.comp_preimage, map_openSiteObjectHom]
  exact (mem_preimage_iff_factors B S hS U hU.rep
      (chartOpenRestriction B S hS V W).1.hom Q k).symm.trans
    (h1.trans ((mem_preimage_iff_factors B S hS U hU.rep V.1.hom Q
      (k ≫ openSiteObjectHom B S hS V.1.left W)).trans
      ((siteMap_factors_openImmersion_iff B S hS Q (hU.rep.pullback V.1.hom) V.1.left
        (hU.rep.snd V.1.hom) (k ≫ openSiteObjectHom B S hS V.1.left W)).trans
          (iff_of_eq (congrArg (· = ⊤) h4)))))

end Site

/-! ### Descent of subfunctors along a surjective étale chart -/

/-- A subsheaf of an algebraic space is everything as soon as its inverse image along one surjective
étale scheme chart is everything. -/
lemma subfunctor_eq_top_of_isSurjective_isEtale_preimage
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (Z : Subfunctor Y)
    (hZ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Z.toFunctor)
    (V : BigFppfOver B S hS) (f : yoneda.obj V ⟶ Y)
    (hsurj : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) f)
    (hetale : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) f)
    (hpre : Z.preimage f = ⊤) : Z = ⊤ := by
  have := isLocallySurjective_of_surjective_etale B S hS f hsurj hetale
  exact top_le_iff.1 (Subfunctor.le_of_preimage_le_of_isLocallySurjective
    (BigFppfOver.topology B S hS) f hY.isSheaf hZ (hpre.symm ▸ le_top))

/-! ### The scheme-theoretic closure of an open subspace in a chart -/

section Image

/-- **The scheme-theoretic closure of the inverse image of an open subspace in a chart.** For
an open subspace `U ⊆ X` and a scheme chart `φ : V ⟶ X`, the scheme-theoretic closure of
`U ×_X V` in `V` is everything exactly when the morphism of schemes representing `U ×_X V` is
scheme-theoretically dominant. -/
lemma schemeTheoreticImageSubfunctor_preimage_eq_top_iff
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor X}
    (hU : IsOpenImmersion B S hS U.ι) {V : BigFppfOver B S hS} (φ : yoneda.obj V ⟶ X) :
    schemeTheoreticImageSubfunctor B S hS (U.preimage φ).ι = ⊤ ↔
      IsSchemeTheoreticallyDominant ((BigFppfOver.toScheme B S hS).map (hU.rep.snd φ)) := by
  have hrange : Subfunctor.range ((U.preimage φ).ι) =
      Subfunctor.range (yoneda.map (hU.rep.snd φ)) := by
    rw [← preimageIso_hom_ι B S hS U hU.rep φ, Subfunctor.range_comp,
      Subfunctor.range_eq_top (p := (preimageIso B S hS U hU.rep φ).hom), Subfunctor.image_top]
  rw [schemeTheoreticImageSubfunctor_congr_range B S hS _ _
    (isAlgebraicSpace_yoneda B S hS V) hrange]
  exact schemeTheoreticImageSubfunctor_yoneda_eq_top_iff B S hS (hU.rep.snd φ)

end Image

/-! ### Injectivity over every chart -/

section Charts

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor X}

/-- **Scheme-theoretic dominance over every chart.** For an open subspace `U ⊆ X` the
structure-sheaf map of the morphism of schemes representing `U ×_X V` is a monomorphism for every
étale scheme chart `V` of `X` exactly when that morphism is scheme-theoretically dominant for every
such chart. -/
lemma forall_mono_c_iff_forall_isSchemeTheoreticallyDominant
    (hU : IsOpenImmersion B S hS U.ι) :
    (∀ V : SmallEtale B S hS X,
        Mono ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom)).c) ↔
      ∀ V : SmallEtale B S hS X, IsSchemeTheoreticallyDominant
        ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom)) := by
  constructor
  · intro h V
    exact ⟨ker_eq_bot_of_app_injective_affine _ fun W ↦
      (mono_c_iff_app_injective _).mp (h V) W.1⟩
  · intro h V
    have := isOpenImmersion_snd B S hS hU V.1.hom
    refine (isSchemeTheoreticallyDense_opensRange_iff_mono
      ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom))).1 fun P ↦ ?_
    have : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map
        (hU.rep.snd (chartOpenRestriction B S hS V P).1.hom)) :=
      isOpenImmersion_snd B S hS hU (chartOpenRestriction B S hS V P).1.hom
    let W := P.ι ⁻¹ᵁ ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom)).opensRange
    let k : W.toScheme ⟶ (BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS V.1.left P) :=
      W.ι
    have : AlgebraicGeometry.IsOpenImmersion k :=
      inferInstanceAs (AlgebraicGeometry.IsOpenImmersion W.ι)
    exact isSchemeTheoreticallyDominant_of_opensRange_eq _ k
      (opensRange_snd_chartOpenRestriction B S hS hU V P) (h (chartOpenRestriction B S hS V P))

end Charts

end Space

end AlgebraicGeometry

end
