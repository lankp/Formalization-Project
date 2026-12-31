/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiCompactImageFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RepresentedClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import Preliminaries.SitesAndSheaves.LocallySurjectiveBaseChange
public import Preliminaries.SitesAndSheaves.LocallySurjectiveSubfunctor
public import SchemeTheory.Schemes.QuasiCoherent.IdealSheafComap
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SchemeImageDominant
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flat base change of the scheme-theoretic image of a quasi-compact morphism

Let `f : X ⟶ Y` be a flat morphism of algebraic spaces over a scheme `S` and let `g : V ⟶ Y` be a
quasi-compact one.  The scheme-theoretic image of the base change `V ×_Y X ⟶ X` is the inverse image
along `f` of the scheme-theoretic image of `g`.

## Main results

* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_pullback_snd_yoneda_of_flat`: the case of
  morphisms of the site.
* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_pullback_snd_of_isFlat_of_isQuasiCompact`:
  the general case; the primed variant is about presheaves which are algebraic spaces.

## References

* [Stacks Project, Tag 089E](https://stacks.math.columbia.edu/tag/089E)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 081I](https://stacks.math.columbia.edu/tag/081I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- In a cartesian square of presheaves of types, the inverse image of the range of one side
along the opposite side is the range of the parallel projection. -/
private lemma range_preimage_eq_of_isPullback {C : Type*} [Category C]
    {A R X Y : Cᵒᵖ ⥤ Type u} {a : A ⟶ R} {b : A ⟶ X} {j : R ⟶ Y} {f : X ⟶ Y}
    (h : IsPullback a b j f) :
    (Subfunctor.range j).preimage f = Subfunctor.range b := by
  ext U x
  exact Set.ext_iff.mp (Types.range_snd_of_isPullback
    (h.map ((evaluation Cᵒᵖ (Type u)).obj U))).symm x

/-- The kernel ideal sheaf of a base change of a represented closed immersion is the inverse
image of its kernel ideal sheaf. -/
private lemma ker_pullback_snd_of_isClosedImmersion {R X Y : BigFppfOver B S hS}
    (j : R ⟶ Y) (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)] :
    ((BigFppfOver.toScheme B S hS).map (pullback.snd j f)).ker =
      ((BigFppfOver.toScheme B S hS).map j).ker.comap
        ((BigFppfOver.toScheme B S hS).map f) := by
  have sq := ((IsPullback.of_hasPullback j f).map (BigFppfOver.toScheme B S hS)).flip
  rw [← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

/-- The base change of a represented closed immersion is a closed immersion. -/
private lemma isClosedImmersion_map_pullback_snd {R X Y : BigFppfOver B S hS}
    (j : R ⟶ Y) (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)] :
    AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (pullback.snd j f)) :=
  AlgebraicGeometry.IsClosedImmersion.isStableUnderBaseChange.of_isPullback
    ((IsPullback.of_hasPullback j f).map (BigFppfOver.toScheme B S hS)) ‹_›

/-- For a flat morphism `f` of the big fppf category over `S` and a quasi-compact morphism `g`
of the site with the same target, the scheme-theoretic image of the base change of `g` along
`f` is the inverse image along `f` of the scheme-theoretic image of `g`. -/
@[ega "IV 2.3.2" "more general"]
theorem schemeTheoreticImageSubfunctor_pullback_snd_yoneda_of_flat
    {X Y V : BigFppfOver B S hS} (f : X ⟶ Y) (g : V ⟶ Y)
    [AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map f)]
    [AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map g)] :
    schemeTheoreticImageSubfunctor B S hS (yoneda.map (pullback.snd g f)) =
      (schemeTheoreticImageSubfunctor B S hS (yoneda.map g)).preimage (yoneda.map f) := by
  obtain ⟨R, j, _, hjker, hI⟩ :=
    exists_isClosedImmersion_schemeTheoreticImageSubfunctor_eq_range B S hS g
  obtain ⟨T, k, _, hkker, hJ⟩ :=
    exists_isClosedImmersion_schemeTheoreticImageSubfunctor_eq_range B S hS (pullback.snd g f)
  have sqg := (IsPullback.of_hasPullback g f).map (BigFppfOver.toScheme B S hS)
  have := isClosedImmersion_map_pullback_snd B S hS j f
  rw [hJ, hI, range_preimage_eq_of_isPullback ((IsPullback.of_hasPullback j f).map yoneda),
    range_yoneda_map_eq_iff_ker_eq, hkker, ← sqg.isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso,
    AlgebraicGeometry.ker_pullback_snd_eq_comap, ker_pullback_snd_of_isClosedImmersion, hjker]

/-- Precomposition with a locally surjective morphism does not change the scheme-theoretic
image. -/
private lemma schemeTheoreticImageSubfunctor_precomp_locallySurjective
    {W V Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (w : W ⟶ V) (g : V ⟶ Y)
    [Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) w] :
    schemeTheoreticImageSubfunctor B S hS (w ≫ g) =
      schemeTheoreticImageSubfunctor B S hS g := by
  refine le_antisymm (schemeTheoreticImageSubfunctor_le B S hS _
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS g hY)
    ((Subfunctor.range_comp_le _ _).trans
      (range_le_schemeTheoreticImageSubfunctor B S hS g))) ?_
  refine schemeTheoreticImageSubfunctor_le B S hS g
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (w ≫ g) hY) ?_
  exact Subfunctor.range_le_of_isLocallySurjective (BigFppfOver.topology B S hS) w g hY.isSheaf
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (w ≫ g) hY).1.isSheaf
    (range_le_schemeTheoreticImageSubfunctor B S hS (w ≫ g))

/-- Two closed subspaces of a representable presheaf whose inverse images along the opens of an
affine open cover agree are equal. -/
private lemma closedSubspace_eq_of_affineOpen_cover (U : BigFppfOver B S hS)
    (A C : Subfunctor (yoneda.obj U)) (hA : IsClosedSubspace B S hS A)
    (hC : IsClosedSubspace B S hS C)
    {ι : Type*} (O : ι → ((BigFppfOver.toScheme B S hS).obj U).affineOpens)
    (hO : ⨆ i, (O i).1 = ⊤)
    (h : ∀ i, A.preimage (yoneda.map (openSiteObjectHom B S hS U (O i).1)) =
      C.preimage (yoneda.map (openSiteObjectHom B S hS U (O i).1))) : A = C := by
  obtain ⟨R, j, _, rfl⟩ := exists_closedImmersion_range B S hS A hA
  obtain ⟨T, k, _, rfl⟩ := exists_closedImmersion_range B S hS C hC
  rw [range_yoneda_map_eq_iff_ker_eq]
  have : ∀ i, IsAffine (O i).1.toScheme := fun i ↦ (O i).2
  refine Scheme.IdealSheafData.eq_of_comap_eq_of_iUnion_range_eq_univ (fun i ↦ (O i).1.ι)
    (by simpa using congrArg SetLike.coe hO) fun i ↦ ?_
  let l := openSiteObjectHom B S hS U (O i).1
  have := isClosedImmersion_map_pullback_snd B S hS j l
  have := isClosedImmersion_map_pullback_snd B S hS k l
  have hi := h i
  rw [range_preimage_eq_of_isPullback ((IsPullback.of_hasPullback j l).map yoneda),
    range_preimage_eq_of_isPullback ((IsPullback.of_hasPullback k l).map yoneda),
    range_yoneda_map_eq_iff_ker_eq, ker_pullback_snd_of_isClosedImmersion,
    ker_pullback_snd_of_isClosedImmersion] at hi
  exact hi

/-- The composite of the inclusion of an open subscheme with an étale morphism out of a
representable presheaf is étale. -/
private lemma isEtale_openSiteObjectHom_comp {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {T : BigFppfOver B S hS} (W : ((BigFppfOver.toScheme B S hS).obj T).Opens)
    (a : yoneda.obj T ⟶ G) (ha : IsEtale B S hS a) :
    IsEtale B S hS (yoneda.map (openSiteObjectHom B S hS T W) ≫ a) :=
  isEtale_of_presheaf_etale B S hS (MorphismProperty.comp_mem _ _ _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS (@AlgebraicGeometry.Etale.{u}) _).2
      (inferInstanceAs (AlgebraicGeometry.Etale W.ι))) (presheaf_etale_of_isEtale B S hS ha))

/-- In any cartesian square, the scheme-theoretic image of the base change of a quasi-compact
morphism along an étale morphism is the inverse image of its scheme-theoretic image. -/
@[ega "IV 2.3.2" "special case"]
private lemma schemeTheoreticImageSubfunctor_of_isPullback_of_isEtale
    {A D X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hD : IsAlgebraicSpace B S hS D) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    {a : A ⟶ D} {b : A ⟶ X} {g : D ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback a b g f) (hg : IsQuasiCompact B S hS g) (hf : IsEtale B S hS f) :
    schemeTheoreticImageSubfunctor B S hS b =
      (schemeTheoreticImageSubfunctor B S hS g).preimage f := by
  rw [← schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_isQuasiCompact'
    B S hS g f hD hY hX hg hf]
  refine schemeTheoreticImageSubfunctor_congr_range B S hS b (pullback.snd g f) hX ?_
  rw [← range_preimage_eq_of_isPullback sq,
    ← range_preimage_eq_of_isPullback (IsPullback.of_hasPullback g f)]

/-- For a flat morphism `f` of the site with affine target and a quasi-compact morphism `g`
from an algebraic space to that target, the scheme-theoretic image of a base change of `g` along
`f` is the inverse image of the scheme-theoretic image of `g`. -/
@[ega "IV 2.3.2" "special case"]
private lemma schemeTheoreticImageSubfunctor_of_isPullback_of_flat_isAffine
    {X Y : BigFppfOver B S hS} {A V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hV : IsAlgebraicSpace B S hS V) (f : X ⟶ Y) (g : V ⟶ yoneda.obj Y)
    [AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map f)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Y)]
    (hg : IsQuasiCompact B S hS g)
    {a : A ⟶ V} {b : A ⟶ yoneda.obj X} (sq : IsPullback a b g (yoneda.map f)) :
    schemeTheoreticImageSubfunctor B S hS b =
      (schemeTheoreticImageSubfunctor B S hS g).preimage (yoneda.map f) := by
  have hY := isAlgebraicSpace_yoneda B S hS Y
  have hX := isAlgebraicSpace_yoneda B S hS X
  have hVqc : IsQuasiCompactSpace B S hS V :=
    isQuasiCompactSpace_of_iso B S hS (asIso (pullback.snd (𝟙 _) g))
      (hg _ hY (isQuasiCompact_yoneda_of_compact B S hS Y inferInstance) (𝟙 _))
  obtain ⟨W, w, hWaff, hwS, hwE⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS V hV).mp hVqc
  have hw := isLocallySurjective_of_surjective_etale B S hS w hwS
    (presheaf_etale_of_isEtale B S hS hwE)
  obtain ⟨g₀, hg₀⟩ := yoneda.map_surjective (w ≫ g)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj W) := hWaff
  have : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map g₀) := inferInstance
  have s' : IsPullback (yoneda.map (pullback.fst g₀ f)) (yoneda.map (pullback.snd g₀ f))
      (w ≫ g) (yoneda.map f) := hg₀ ▸ (IsPullback.of_hasPullback g₀ f).map yoneda
  have hKI : schemeTheoreticImageSubfunctor B S hS (yoneda.map g₀) =
      schemeTheoreticImageSubfunctor B S hS g := by
    rw [hg₀]
    exact schemeTheoreticImageSubfunctor_precomp_locallySurjective B S hS hY w g
  have hLJ : schemeTheoreticImageSubfunctor B S hS (yoneda.map (pullback.snd g₀ f)) =
      schemeTheoreticImageSubfunctor B S hS b := by
    have heq : sq.lift (yoneda.map (pullback.fst g₀ f) ≫ w)
        (yoneda.map (pullback.snd g₀ f)) (by rw [Category.assoc, s'.w]) ≫ b =
        yoneda.map (pullback.snd g₀ f) := sq.lift_snd _ _ _
    rw [← heq]
    have := Presheaf.isLocallySurjective_of_isPullback (BigFppfOver.topology B S hS)
      (s'.of_bot' sq).flip
    exact schemeTheoreticImageSubfunctor_precomp_locallySurjective B S hS hX _ b
  rw [← hLJ, ← hKI]
  exact schemeTheoreticImageSubfunctor_pullback_snd_yoneda_of_flat B S hS f g₀

/-- For étale charts `a` of `X` and `b` of `Y` fitting in a commuting square over `f` whose
morphism of schemes is flat, with `b` affine, the inverse images along `a` of the
scheme-theoretic image of the base change of `g` and of the inverse image of the
scheme-theoretic image of `g` agree. -/
private lemma schemeTheoreticImageSubfunctor_preimage_of_chart_square
    {X Y V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hV : IsAlgebraicSpace B S hS V) (f : X ⟶ Y) (g : V ⟶ Y)
    (hg : IsQuasiCompact B S hS g)
    {T U : BigFppfOver B S hS} (a : yoneda.obj T ⟶ X) (b : yoneda.obj U ⟶ Y) (k : T ⟶ U)
    (ha : IsEtale B S hS a) (hb : IsEtale B S hS b)
    (hcomm : yoneda.map k ≫ b = a ≫ f)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map k)] :
    (schemeTheoreticImageSubfunctor B S hS (pullback.snd g f)).preimage a =
      ((schemeTheoreticImageSubfunctor B S hS g).preimage f).preimage a := by
  have hT := isAlgebraicSpace_yoneda B S hS T
  have hU := isAlgebraicSpace_yoneda B S hS U
  have hJT := schemeTheoreticImageSubfunctor_of_isPullback_of_isEtale B S hS
    (isAlgebraicSpace_pullback B S hS g f hV hX hY) hT hX
    (IsPullback.of_hasPullback (pullback.snd g f) a)
    (isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback g f) hg) ha
  have hK := schemeTheoreticImageSubfunctor_of_isPullback_of_flat_isAffine B S hS
    (isAlgebraicSpace_pullback B S hS g b hV hU hY) k (pullback.snd g b)
    (isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback g b) hg)
    (IsPullback.of_hasPullback (pullback.snd g b) (yoneda.map k))
  have hKJ : schemeTheoreticImageSubfunctor B S hS
        (pullback.snd (pullback.snd g b) (yoneda.map k)) =
      schemeTheoreticImageSubfunctor B S hS (pullback.snd (pullback.snd g f) a) := by
    refine schemeTheoreticImageSubfunctor_congr_range B S hS _ _ hT ?_
    rw [← range_preimage_eq_of_isPullback
        (IsPullback.of_hasPullback (pullback.snd g b) (yoneda.map k)),
      ← range_preimage_eq_of_isPullback (IsPullback.of_hasPullback (pullback.snd g f) a),
      ← range_preimage_eq_of_isPullback (IsPullback.of_hasPullback g b),
      ← range_preimage_eq_of_isPullback (IsPullback.of_hasPullback g f),
      ← Subfunctor.preimage_comp, ← Subfunctor.preimage_comp, hcomm]
  rw [← hJT, ← hKJ, hK, schemeTheoreticImageSubfunctor_of_isPullback_of_isEtale B S hS hV hU hY
    (IsPullback.of_hasPullback g b) hg hb, ← Subfunctor.preimage_comp, ← Subfunctor.preimage_comp,
    hcomm]

/-- A morphism `k : T ⟶ U` of the site which carries an open subscheme `L` of `T` into an open
subscheme `W` of `U` restricts to a morphism from `L` to `W`. -/
private lemma exists_openSiteObjectHom_comp_eq {T U : BigFppfOver B S hS} (k : T ⟶ U)
    {L : ((BigFppfOver.toScheme B S hS).obj T).Opens}
    {W : ((BigFppfOver.toScheme B S hS).obj U).Opens}
    (h : L ≤ (BigFppfOver.toScheme B S hS).map k ⁻¹ᵁ W) :
    ∃ l : openSiteObject B S hS T L ⟶ openSiteObject B S hS U W,
      l ≫ openSiteObjectHom B S hS U W = openSiteObjectHom B S hS T L ≫ k := by
  let l : (BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS T L) ⟶
      (BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS U W) :=
    ((BigFppfOver.toScheme B S hS).map k).resLE W L h
  have hl : l ≫ (BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS U W) =
      (BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS T L ≫ k) :=
    (Scheme.Hom.resLE_comp_ι _ h).trans
      ((BigFppfOver.toScheme B S hS).map_comp (openSiteObjectHom B S hS T L) k).symm
  refine ⟨BigFppfOver.homOfCompEq B S hS l ?_, (BigFppfOver.toScheme B S hS).map_injective ?_⟩
  · rw [← BigFppfOver.toScheme_map_comp_hom (openSiteObjectHom B S hS U W), ← Category.assoc, hl,
      BigFppfOver.toScheme_map_comp_hom]
  · rw [Functor.map_comp, BigFppfOver.toScheme_map_homOfCompEq, hl]

/-- For étale charts `a` of `X` and `b` of `Y` fitting in a commuting square over a flat morphism
`f`, the inverse images along `a` of the scheme-theoretic image of the base change of `g` and of the
inverse image of the scheme-theoretic image of `g` agree. -/
private lemma schemeTheoreticImageSubfunctor_preimage_of_isFlat
    {X Y V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : V ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hV : IsAlgebraicSpace B S hS V) (hf : IsFlat B S hS f) (hg : IsQuasiCompact B S hS g)
    {T U : BigFppfOver B S hS} (a : yoneda.obj T ⟶ X) (b : yoneda.obj U ⟶ Y) (k : T ⟶ U)
    (ha : IsEtale B S hS a) (hb : IsEtale B S hS b) (hcomm : a ≫ f = yoneda.map k ≫ b) :
    (schemeTheoreticImageSubfunctor B S hS (pullback.snd g f)).preimage a =
      ((schemeTheoreticImageSubfunctor B S hS g).preimage f).preimage a := by
  have hT := isAlgebraicSpace_yoneda B S hS T
  refine closedSubspace_eq_of_affineOpen_cover B S hS T _ _
    (isClosedSubspace_preimage B S hS a _ hX hT
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (pullback.snd g f) hX))
    (isClosedSubspace_preimage B S hS a _ hX hT (isClosedSubspace_preimage B S hS f _ hY hX
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS g hY)))
    (ι := {p : ((BigFppfOver.toScheme B S hS).obj T).affineOpens ×
      ((BigFppfOver.toScheme B S hS).obj U).affineOpens //
        p.1.1 ≤ (BigFppfOver.toScheme B S hS).map k ⁻¹ᵁ p.2.1}) (fun d ↦ d.1.1)
    (top_le_iff.mp fun x _ ↦ ?_) fun ⟨⟨L, W⟩, hLW⟩ ↦ ?_
  · obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
      (show (BigFppfOver.toScheme B S hS).map k x ∈
        (⊤ : ((BigFppfOver.toScheme B S hS).obj U).Opens) from trivial)
    obtain ⟨L, hL, hxL, hLW⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ (BigFppfOver.toScheme B S hS).map k ⁻¹ᵁ W from hxW)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨⟨L, hL⟩, ⟨W, hW⟩⟩, hLW⟩, hxL⟩
  · obtain ⟨l, hl⟩ := exists_openSiteObjectHom_comp_eq B S hS k hLW
    have haL := isEtale_openSiteObjectHom_comp B S hS L.1 a ha
    have hbW := isEtale_openSiteObjectHom_comp B S hS W.1 b hb
    have hc : yoneda.map l ≫ yoneda.map (openSiteObjectHom B S hS U W.1) ≫ b =
        (yoneda.map (openSiteObjectHom B S hS T L.1) ≫ a) ≫ f := by
      rw [← Category.assoc, ← yoneda.map_comp, hl, yoneda.map_comp, Category.assoc, Category.assoc,
        hcomm]
    have : AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map l) :=
      hf _ _ _ _ l (presheaf_etale_of_isEtale B S hS haL) (presheaf_etale_of_isEtale B S hS hbW) hc
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS U W.1)) := W.2
    exact schemeTheoreticImageSubfunctor_preimage_of_chart_square B S hS hX hY hV f g hg _ _ l haL
      hbW hc

/-- For morphisms of presheaves on the big fppf category over `S` carrying algebraicity
hypotheses: for a flat `f : X ⟶ Y` and a quasi-compact `g : V ⟶ Y`, the
scheme-theoretic image of `V ×_Y X ⟶ X` is the inverse image along `f` of the scheme-theoretic
image of `g`. -/
@[ega "IV 2.3.2" "more general"]
theorem schemeTheoreticImageSubfunctor_pullback_snd_of_isFlat_of_isQuasiCompact'
    {X Y V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : V ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hV : IsAlgebraicSpace B S hS V) (hf : IsFlat B S hS f)
    (hg : IsQuasiCompact B S hS g) :
    schemeTheoreticImageSubfunctor B S hS (pullback.snd g f) =
      (schemeTheoreticImageSubfunctor B S hS g).preimage f := by
  obtain ⟨T, U, a, b, k, ha, hb, has, hcomm, -⟩ :=
    (isFlat_tfae B S hS hX hY f).out 1 8 |>.mp hf
  have := isLocallySurjective_of_surjective_etale B S hS a
    ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX T a).2 has)
    (presheaf_etale_of_isEtale B S hS ha)
  have he := schemeTheoreticImageSubfunctor_preimage_of_isFlat B S hS f g hX hY hV hf hg a b k ha hb
    hcomm
  have hI := isClosedSubspace_preimage B S hS f _ hY hX
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS g hY)
  have hJ := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (pullback.snd g f) hX
  exact le_antisymm
    (Subfunctor.le_of_preimage_le_of_isLocallySurjective (BigFppfOver.topology B S hS) a hX.isSheaf
      hI.1.isSheaf he.le)
    (Subfunctor.le_of_preimage_le_of_isLocallySurjective (BigFppfOver.topology B S hS) a hX.isSheaf
      hJ.1.isSheaf he.ge)

/-- The scheme-theoretic image of a quasi-compact morphism `g : V ⟶ Y` of
algebraic spaces over `S` commutes with flat base change: for a flat `f : X ⟶ Y`, the
scheme-theoretic image of `V ×_Y X ⟶ X` is the inverse image along `f` of the scheme-theoretic
image of `g`. -/
@[stacks 089E, ega "IV 2.3.2"]
theorem schemeTheoreticImageSubfunctor_pullback_snd_of_isFlat_of_isQuasiCompact
    {X Y V : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : V ⟶ Y)
    (hf : IsFlat B S hS f.hom) (hg : IsQuasiCompact B S hS g.hom) :
    schemeTheoreticImageSubfunctor B S hS (pullback.snd g.hom f.hom) =
      (schemeTheoreticImageSubfunctor B S hS g.hom).preimage f.hom :=
  schemeTheoreticImageSubfunctor_pullback_snd_of_isFlat_of_isQuasiCompact' B S hS f.hom g.hom
    X.2 Y.2 V.2 hf hg

end AlgebraicGeometry.Space

end
