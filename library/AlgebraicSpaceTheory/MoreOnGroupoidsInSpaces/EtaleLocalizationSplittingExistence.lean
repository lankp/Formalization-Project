/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationSplittingExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationStabilizerPart
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeEtaleLocalization
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.EtaleCover.FiniteOpenUnion
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.EtaleCover.EtaleDecomposition
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.EtaleCover.SurjectiveChart
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.GroupoidAssembly.ArrowComposition
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.GroupoidAssembly.TargetIdentities
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.GroupoidAssembly.SectionGroupoid
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite

/-!
# The finite part of a groupoid scheme and its points over a point of the objects

Let `(U, R, s, t, c)` be a groupoid scheme with separated source and target locally of finite type,
read as a groupoid in algebraic spaces over the big fppf site (`GroupoidScheme.realization`). Its
*finite part* is a groupoid `(U', Z_univ, s', t', c')` with an étale morphism `g : U' ⟶ U`: over a
scheme `T`, a section of `U'` is a morphism `T ⟶ U` with an open subspace of `T ×_U R` that is
finite over `T` and contains the unit section ([Stacks, Tag 04RU]).

Let `u` be a point of `U` and `F_u = R ×_{s, U} Spec κ(u)` the fibre of the source. An open of `F_u`
that is finite over `κ(u)` gives an open subspace of `Spec κ(u) ×_U R` finite over `Spec κ(u)`, so a
section over `Spec κ(u)` of the presheaf of finite open subspaces. If the open contains the unit
arrow at `u`, this is a point of `U'` over `u`. Such points are the start of the étale localization
of a groupoid at `u` ([Stacks, Tag 03FM]).

## Main definitions

* `AlgebraicGeometry.Space.realizationFinitePart`: the finite part of the realization of a groupoid
  scheme whose source and target are separated and locally of finite type.
* `AlgebraicGeometry.Space.unitFibreSection`: the unit arrow at `u` as a section of the fibre.
* `AlgebraicGeometry.Space.fibreFiniteOpenSubspace`: the finite open subspace attached to an open of
  `F_u` finite over `κ(u)` ([Stacks, Tag 04PC]).
* `AlgebraicGeometry.Space.fibrePresheafSection`: the corresponding section over `Spec κ(u)`.

## Implementation notes

The hypotheses `hS`, `hU`, `hR`, `hP` and `hK` say that the site contains the base scheme, the
object scheme, the arrow scheme, the scheme of composable pairs and `Spec κ(u)`.

The fibre formed in the site has `F_u` as its underlying scheme
(`AlgebraicGeometry.Space.etaleLocalFibreIso`), and an open subscheme of a scheme of the site lies
in the site. So an open of `F_u` gives a monomorphism of presheaves into `Spec κ(u) ×_U R`, whose
range is the open subspace.

## References

* [Stacks Project, Tag 03FM](https://stacks.math.columbia.edu/tag/03FM)
* [Stacks Project, Tag 04PC](https://stacks.math.columbia.edu/tag/04PC)
* [Stacks Project, Tag 04PE](https://stacks.math.columbia.edu/tag/04PE)
* [Stacks Project, Tag 04RR](https://stacks.math.columbia.edu/tag/04RR)
* [Stacks Project, Tag 04RU](https://stacks.math.columbia.edu/tag/04RU)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S)
  (C : BigFppfSite.{u}) (hS : C.Contains S) (hU : C.Contains G.objects.left)
  (hR : C.Contains G.arrows.left) (hP : C.Contains (pullback G.source G.target).left)

/-- The source morphism of the realization of a groupoid scheme is separated as a morphism of
algebraic spaces as soon as the source of the groupoid scheme is separated as a morphism of
schemes. -/
theorem isSeparated_realization_source [AlgebraicGeometry.IsSeparated G.source.left] :
    IsSeparated C S hS (G.realization C hS hU hR hP).source.hom :=
  (isSeparated_yoneda_map_iff C S hS (schemeSiteMap C hS hR hU G.source)).2
    (show AlgebraicGeometry.IsSeparated G.source.left from inferInstance)

/-- The target morphism of the realization of a groupoid scheme is separated as a morphism of
algebraic spaces as soon as the target of the groupoid scheme is separated as a morphism of
schemes. -/
theorem isSeparated_realization_target [AlgebraicGeometry.IsSeparated G.target.left] :
    IsSeparated C S hS (G.realization C hS hU hR hP).target.hom :=
  (isSeparated_yoneda_map_iff C S hS (schemeSiteMap C hS hR hU G.target)).2
    (show AlgebraicGeometry.IsSeparated G.target.left from inferInstance)

/-- The source morphism of the realization of a groupoid scheme is locally of finite type as a
morphism of algebraic spaces as soon as the source of the groupoid scheme is locally of finite
type as a morphism of schemes. -/
theorem isLocallyOfFiniteType_realization_source
    [AlgebraicGeometry.LocallyOfFiniteType G.source.left] :
    IsLocallyOfFiniteType C S hS (G.realization C hS hU hR hP).source.hom :=
  (holdsOnEveryEtaleChart_yoneda_map_iff C S hS
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget
    (schemeSiteMap C hS hR hU G.source)).2
    (show LocallyOfFiniteType G.source.left from inferInstance)

/-- The target morphism of the realization of a groupoid scheme is locally of finite type as a
morphism of algebraic spaces as soon as the target of the groupoid scheme is locally of finite
type as a morphism of schemes. -/
theorem isLocallyOfFiniteType_realization_target
    [AlgebraicGeometry.LocallyOfFiniteType G.target.left] :
    IsLocallyOfFiniteType C S hS (G.realization C hS hU hR hP).target.hom :=
  (holdsOnEveryEtaleChart_yoneda_map_iff C S hS
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget
    (schemeSiteMap C hS hR hU G.target)).2
    (show LocallyOfFiniteType G.target.left from inferInstance)

/-- **Stacks 04RU, clauses (1) and (2)** for the realization of a groupoid scheme whose source
and target are separated and locally of finite type as morphisms of schemes: the object space
`U' = (R_s/U, e)_fin` with its étale projection `g : U' ⟶ U`, and the universal open and closed
subspace `Z_univ ⊂ R ×_{s, U, g} U'` finite over `U'` which contains the base change of the
unit. -/
def realizationFinitePart [AlgebraicGeometry.IsSeparated G.source.left]
    [AlgebraicGeometry.IsSeparated G.target.left]
    [AlgebraicGeometry.LocallyOfFiniteType G.source.left]
    [AlgebraicGeometry.LocallyOfFiniteType G.target.left] :
    FinitePartUniversalOpen (G.realization C hS hU hR hP) :=
  finitePartUniversalOpen _ (isSeparated_realization_source G C hS hU hR hP)
    (isSeparated_realization_target G C hS hU hR hP)
    (isLocallyOfFiniteType_realization_source G C hS hU hR hP)
    (isLocallyOfFiniteType_realization_target G C hS hU hR hP)

/-! ### Finite open subspaces from represented opens -/

attribute [local instance] AlgebraicGeometry.schemeSizeBelow_isClosedUnderIsomorphisms
  AlgebraicGeometry.schemeSizeBelow_isClosedUnderLimitsOfShape_walkingCospan
  AlgebraicGeometry.BigFppfSite.hasPullbacks_schemes
  AlgebraicGeometry.Space.preservesLimitsOfShape_walkingCospan_toScheme
  DCAG.Morphisms.isFinite_isZariskiLocalAtTarget
  DCAG.Morphisms.isFinite_respectsIso

/-- The range of a monomorphism of presheaves out of a representable, which is an open immersion
into the ambient fibre product and whose projection to the base is finite, is a finite open subspace
of that fibre product ([Stacks, Tag 04PC]). -/
def finiteOpenSubspaceOfRange'
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (U W : BigFppfOver B S hS)
    (a : schemeSpace U ⟶ Y)
    (j : yoneda.obj W ⟶ pullback a.hom f.hom) (hmono : Mono j)
    (hj : IsOpenImmersion B S hS j)
    (hfin : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
      (j ≫ pullback.fst a.hom f.hom)) :
    FiniteOpenSubspace B S hS f (schemeSpace U) := by
  have := hmono
  let Z := Subfunctor.range j
  have hZ : IsAlgebraicSpace B S hS Z.toFunctor :=
    AlgebraicGeometry.Space.isAlgebraicSpace_of_iso B S hS (asIso (Subfunctor.toRange j))
      (isAlgebraicSpace_yoneda B S hS W)
  have hopen : IsOpenImmersion B S hS Z.ι := by
    change (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf Z.ι
    rw [← MorphismProperty.cancel_left_of_respectsIso
      (P := (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
        (BigFppfOver.toScheme B S hS)).presheaf) (Subfunctor.toRange j)]
    simpa [Z] using hj
  have hfinite : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsFinite.{u}) (BigFppfOver.toScheme B S hS)).presheaf
      (Z.ι ≫ pullback.fst a.hom f.hom) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso
      (P := (MorphismProperty.inverseImage (@AlgebraicGeometry.IsFinite.{u})
        (BigFppfOver.toScheme B S hS)).presheaf) (Subfunctor.toRange j)]
    simpa [← Category.assoc, Z] using hfin
  exact ⟨a, Z, ⟨hZ, hopen⟩, isFinite_of_presheaf_isFinite _ hfinite⟩

/-- An open subscheme of the underlying scheme of an object of the site, as an object of the site:
it lies in the site because an open immersion is a monomorphism locally of finite presentation
([Stacks, Tag 000R], part (3)). -/
def etaleLocalSiteOpenObject
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS)
    {W : Scheme.{u}} (j : W ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) : BigFppfOver B S hS :=
  Over.mk (ObjectProperty.homMk (j ≫ T.hom.hom) :
    B.obj (show B.Contains W from by
      let := hj
      exact Scheme.size_lt_of_isOpenImmersion j T.left.property) ⟶ B.obj hS)

/-- The inclusion of that object of the site into the ambient one. -/
def siteOpenMap
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS)
    {W : Scheme.{u}} (j : W ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    etaleLocalSiteOpenObject B S hS T j hj ⟶ T :=
  Over.homMk (ObjectProperty.homMk j) (by rfl)

/-- The underlying morphism of schemes of that inclusion is the given open immersion. -/
theorem toScheme_map_siteOpenMap
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS)
    {W : Scheme.{u}} (j : W ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    (BigFppfOver.toScheme B S hS).map (siteOpenMap B S hS T j hj) = j := rfl

/-! ### The fibre of the source over a residue field point -/

section Fibre

variable {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S)
  (C : BigFppfSite.{u}) (hS : C.Contains S) (hU : C.Contains G.objects.left)
  (hR : C.Contains G.arrows.left) (u : G.objects.left)
  (hK : C.Contains (Spec (G.objects.left.residueField u)))

/-- The spectrum of the residue field at a point `u` of the object scheme, as a scheme over `S`
through the canonical morphism to the object scheme. -/
abbrev residueOver : Over S :=
  Over.mk (G.objects.left.fromSpecResidueField u ≫ G.objects.hom)

/-- The canonical morphism `Spec κ(u) ⟶ U` of schemes over `S`. -/
abbrev residuePoint : residueOver G u ⟶ G.objects :=
  Over.homMk (G.objects.left.fromSpecResidueField u)

/-- The canonical morphism `Spec κ(u) ⟶ U`, read as a morphism of the site over `S`. -/
abbrev residueSiteMap :
    schemeSiteObject C hS (X := residueOver G u) hK ⟶
      schemeSiteObject C hS (X := G.objects) hU :=
  schemeSiteMap C hS (X := residueOver G u) (Y := G.objects) hK hU (residuePoint G u)

/-- The source morphism `s : R ⟶ U` of the groupoid scheme, read as a morphism of the site
over `S`. -/
abbrev sourceSiteMap :
    schemeSiteObject C hS (X := G.arrows) hR ⟶ schemeSiteObject C hS (X := G.objects) hU :=
  schemeSiteMap C hS (X := G.arrows) (Y := G.objects) hR hU G.source

/-- The fibre `Spec κ(u) ×_{u, U, s} R` of the source over the residue field point, formed in
the site over `S`. -/
abbrev fibreSiteObject : BigFppfOver C S hS :=
  pullback (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)

/-- The underlying scheme of the fibre formed in the site is the scheme-theoretic fibre
`F_u = R ×_{s, U} Spec κ(u)` of the source over `u`: the comparison functor to schemes preserves
fibre products, and the two fibre products are formed in opposite orders. -/
def etaleLocalFibreIso :
    (BigFppfOver.toScheme C S hS).obj (fibreSiteObject G C hS hU hR u hK) ≅
      G.source.left.fiber u :=
  (PreservesPullback.iso (BigFppfOver.toScheme C S hS)
      (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)).trans
    (pullbackSymmetry _ _)

/-- Under the comparison with the scheme-theoretic fibre, the projection of the fibre formed in
the site to the arrow scheme is the inclusion of the scheme-theoretic fibre. -/
theorem fibreIso_hom_comp_fiberι :
    (etaleLocalFibreIso G C hS hU hR u hK).hom ≫ G.source.left.fiberι u =
      (BigFppfOver.toScheme C S hS).map
        (pullback.snd (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)) := by
  change (PreservesPullback.iso (BigFppfOver.toScheme C S hS)
      (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)).hom ≫
    (pullbackSymmetry _ _).hom ≫ pullback.fst _ _ = _
  rw [pullbackSymmetry_hom_comp_fst, PreservesPullback.iso_hom_snd]

/-- Under the comparison with the scheme-theoretic fibre, the projection of the fibre formed in
the site to `Spec κ(u)` is the structure morphism of the scheme-theoretic fibre. -/
theorem fibreIso_hom_comp_fiberToSpecResidueField :
    (etaleLocalFibreIso G C hS hU hR u hK).hom ≫ G.source.left.fiberToSpecResidueField u =
      (BigFppfOver.toScheme C S hS).map
        (pullback.fst (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)) := by
  change (PreservesPullback.iso (BigFppfOver.toScheme C S hS)
      (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)).hom ≫
    (pullbackSymmetry _ _).hom ≫ pullback.snd _ _ = _
  rw [pullbackSymmetry_hom_comp_snd, PreservesPullback.iso_hom_fst]

/-! ### The unit section of the fibre -/

variable (hP : C.Contains (pullback G.source G.target).left)
  (F : FinitePartUniversalOpen (G.realization C hS hU hR hP))

/-- The unit arrow `e(u) : Spec κ(u) ⟶ R` of the finite part at the residue field point: the unique
morphism of the site whose Yoneda image is the canonical point of `U` followed by the unit of the
finite part. -/
def unitArrowSite :
    schemeSiteObject C hS (X := residueOver G u) hK ⟶ schemeSiteObject C hS (X := G.arrows) hR :=
  yoneda.preimage (yoneda.map (residueSiteMap G C hS hU u hK) ≫ F.unit.hom)

/-- The defining property of the unit arrow: its Yoneda image is the canonical point of `U`
followed by the unit of the finite part. -/
theorem yoneda_map_unitArrowSite :
    yoneda.map (unitArrowSite G C hS hU hR u hK hP F) =
      yoneda.map (residueSiteMap G C hS hU u hK) ≫ F.unit.hom :=
  yoneda.map_preimage _

/-- A morphism of the site that the unit of the finite part is a section of is a section of the
unit arrow at `u` over the canonical point of `U`. -/
private theorem unitArrowSite_comp_of_unit_comp
    (q : schemeSiteObject C hS (X := G.arrows) hR ⟶ schemeSiteObject C hS (X := G.objects) hU)
    (h : F.unit.hom ≫ yoneda.map q = 𝟙 _) :
    unitArrowSite G C hS hU hR u hK hP F ≫ q = residueSiteMap G C hS hU u hK :=
  yoneda.map_injective (by
    rw [yoneda.map_comp, yoneda_map_unitArrowSite]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k => yoneda.map (residueSiteMap G C hS hU u hK) ≫ k) h).trans
        (Category.comp_id _)))

/-- The unit arrow at `u` has source `u`, because the unit of a finite part is a section of the
source. -/
theorem unitArrowSite_comp_source :
    unitArrowSite G C hS hU hR u hK hP F ≫ sourceSiteMap G C hS hU hR =
      residueSiteMap G C hS hU u hK :=
  unitArrowSite_comp_of_unit_comp G C hS hU hR u hK hP F _ F.unit_source

/-- The unit section `Spec κ(u) ⟶ Spec κ(u) ×_{u, U, s} R` of the fibre: the identity in the
first component and the unit arrow in the second. -/
def unitFibreSection :
    schemeSiteObject C hS (X := residueOver G u) hK ⟶ fibreSiteObject G C hS hU hR u hK :=
  pullback.lift (𝟙 _) (unitArrowSite G C hS hU hR u hK hP F)
    (by rw [Category.id_comp, unitArrowSite_comp_source])

/-- The arrow component of the unit section is the unit arrow. -/
theorem unitFibreSection_comp_snd :
    unitFibreSection G C hS hU hR u hK hP F ≫
        pullback.snd (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR) =
      unitArrowSite G C hS hU hR u hK hP F := pullback.lift_snd _ _ _

/-- The unit section is a section of the fibre over `Spec κ(u)`. -/
theorem unitFibreSection_comp_fst :
    unitFibreSection G C hS hU hR u hK hP F ≫
        pullback.fst (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR) =
      𝟙 _ := pullback.lift_fst _ _ _

/-- The unit section, read in the scheme-theoretic fibre and followed by the inclusion of the
fibre into the arrow scheme, is the unit arrow. -/
theorem unitFibrePoint_comp_fiberι :
    ((BigFppfOver.toScheme C S hS).map (unitFibreSection G C hS hU hR u hK hP F) ≫
        (etaleLocalFibreIso G C hS hU hR u hK).hom) ≫ G.source.left.fiberι u =
      (BigFppfOver.toScheme C S hS).map (unitArrowSite G C hS hU hR u hK hP F) :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun k => (BigFppfOver.toScheme C S hS).map
          (unitFibreSection G C hS hU hR u hK hP F) ≫ k)
        (fibreIso_hom_comp_fiberι G C hS hU hR u hK)).trans
      (((BigFppfOver.toScheme C S hS).map_comp
            (unitFibreSection G C hS hU hR u hK hP F)
            (pullback.snd (residueSiteMap G C hS hU u hK)
              (sourceSiteMap G C hS hU hR))).symm.trans
        (congrArg (BigFppfOver.toScheme C S hS).map
          (unitFibreSection_comp_snd G C hS hU hR u hK hP F))))

/-! ### The finite open subspace cut out by an open of the fibre -/

variable (W : (G.source.left.fiber u).Opens)

/-- An open `W` of the scheme-theoretic fibre, read as an open immersion into the underlying
scheme of the fibre formed in the site. -/
abbrev fibreOpenImmersion :
    W.toScheme ⟶ (BigFppfOver.toScheme C S hS).obj (fibreSiteObject G C hS hU hR u hK) :=
  W.ι ≫ (etaleLocalFibreIso G C hS hU hR u hK).inv

/-- That morphism is an open immersion: it is the open immersion of `W` followed by an
isomorphism. -/
theorem isOpenImmersion_fibreOpenImmersion :
    AlgebraicGeometry.IsOpenImmersion (fibreOpenImmersion G C hS hU hR u hK W) :=
  inferInstance

/-- Composing that open immersion with the projection of the fibre formed in the site to
`Spec κ(u)` is the structure morphism of `W` over the residue field. -/
theorem fibreOpenImmersion_comp_fst :
    fibreOpenImmersion G C hS hU hR u hK W ≫ (BigFppfOver.toScheme C S hS).map
        (pullback.fst (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)) =
      W.ι ≫ G.source.left.fiberToSpecResidueField u := by
  rw [← fibreIso_hom_comp_fiberToSpecResidueField G C hS hU hR u hK]
  change W.ι ≫ (etaleLocalFibreIso G C hS hU hR u hK).inv ≫
    (etaleLocalFibreIso G C hS hU hR u hK).hom ≫ G.source.left.fiberToSpecResidueField u = _
  rw [Iso.inv_hom_id_assoc]

/-- The open `W` of the fibre, as an object of the site over `S`. Its underlying scheme is `W`
itself, and it lies in the site because an open subscheme of a scheme of the site does. -/
abbrev fibreOpenSite : BigFppfOver C S hS :=
  etaleLocalSiteOpenObject C S hS (fibreSiteObject G C hS hU hR u hK)
    (fibreOpenImmersion G C hS hU hR u hK W)
    (isOpenImmersion_fibreOpenImmersion G C hS hU hR u hK W)

/-- The inclusion of that object into the fibre formed in the site. -/
abbrev fibreOpenSiteMap : fibreOpenSite G C hS hU hR u hK W ⟶ fibreSiteObject G C hS hU hR u hK :=
  siteOpenMap C S hS (fibreSiteObject G C hS hU hR u hK)
    (fibreOpenImmersion G C hS hU hR u hK W)
    (isOpenImmersion_fibreOpenImmersion G C hS hU hR u hK W)

/-- Yoneda carries the fibre formed in the site to the fibre product of the presheaves. -/
abbrev fibreYonedaIso :
    yoneda.obj (fibreSiteObject G C hS hU hR u hK) ≅
      pullback (yoneda.map (residueSiteMap G C hS hU u hK))
        (yoneda.map (sourceSiteMap G C hS hU hR)) :=
  ((IsPullback.of_hasPullback (residueSiteMap G C hS hU u hK)
    (sourceSiteMap G C hS hU hR)).map yoneda).isoPullback

/-- The open `W` of the fibre, as a morphism of presheaves into the ambient fibre product
`Spec κ(u) ×_{u, U, s} R`. -/
abbrev fibreOpenPresheafMap :
    yoneda.obj (fibreOpenSite G C hS hU hR u hK W) ⟶
      pullback (yoneda.map (residueSiteMap G C hS hU u hK))
        (yoneda.map (sourceSiteMap G C hS hU hR)) :=
  yoneda.map (fibreOpenSiteMap G C hS hU hR u hK W) ≫ (fibreYonedaIso G C hS hU hR u hK).hom

/-- That morphism is a monomorphism: the underlying morphism of schemes of the inclusion of
`W` is an open immersion, hence a monomorphism, and the comparison functor to schemes and Yoneda
both reflect and preserve monomorphisms. -/
theorem mono_fibreOpenPresheafMap : Mono (fibreOpenPresheafMap G C hS hU hR u hK W) := by
  have h₀ : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme C S hS).map
      (fibreOpenSiteMap G C hS hU hR u hK W)) :=
    isOpenImmersion_fibreOpenImmersion G C hS hU hR u hK W
  let := h₀
  have h₁ : Mono ((BigFppfOver.toScheme C S hS).map
      (fibreOpenSiteMap G C hS hU hR u hK W)) := inferInstance
  have h₂ : Mono (fibreOpenSiteMap G C hS hU hR u hK W) :=
    (BigFppfOver.toScheme C S hS).mono_of_mono_map h₁
  have h₃ : Mono (yoneda.map (fibreOpenSiteMap G C hS hU hR u hK W)) :=
    Functor.map_mono yoneda _
  exact @mono_comp _ _ _ _ _ _ h₃ _ (IsIso.mono_of_iso _)

/-- That morphism is an open immersion of algebraic spaces, being the Yoneda image of a
morphism of the site whose underlying morphism of schemes is an open immersion, followed by an
isomorphism. -/
theorem isOpenImmersion_fibreOpenPresheafMap :
    IsOpenImmersion C S hS (fibreOpenPresheafMap G C hS hU hR u hK W) :=
  MorphismProperty.RespectsIso.postcomp _ _ _
    (FinitePartChart.presheaf_yoneda_map C S hS _ (fibreOpenSiteMap G C hS hU hR u hK W)
      (isOpenImmersion_fibreOpenImmersion G C hS hU hR u hK W))

/-- Composing it with the projection to `Spec κ(u)` is the Yoneda image of the corresponding
composition in the site. -/
theorem fibreOpenPresheafMap_comp_fst :
    fibreOpenPresheafMap G C hS hU hR u hK W ≫
        pullback.fst (yoneda.map (residueSiteMap G C hS hU u hK))
          (yoneda.map (sourceSiteMap G C hS hU hR)) =
      yoneda.map (fibreOpenSiteMap G C hS hU hR u hK W ≫
        pullback.fst (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)) := by
  simp only [fibreOpenPresheafMap, fibreYonedaIso, Category.assoc, Functor.map_comp,
    IsPullback.isoPullback_hom_fst]

/-- Composing it with the projection to `R` is the Yoneda image of the corresponding
composition in the site. -/
theorem fibreOpenPresheafMap_comp_snd :
    fibreOpenPresheafMap G C hS hU hR u hK W ≫
        pullback.snd (yoneda.map (residueSiteMap G C hS hU u hK))
          (yoneda.map (sourceSiteMap G C hS hU hR)) =
      yoneda.map (fibreOpenSiteMap G C hS hU hR u hK W ≫
        pullback.snd (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)) := by
  simp only [fibreOpenPresheafMap, fibreYonedaIso, Category.assoc, Functor.map_comp,
    IsPullback.isoPullback_hom_snd]

/-- When `W` is finite over the residue field, its projection to `Spec κ(u)` inside the ambient
fibre product is finite in the relatively representable sense tested on representables. -/
theorem presheaf_isFinite_fibreOpenPresheafMap
    (hWfin : AlgebraicGeometry.IsFinite (W.ι ≫ G.source.left.fiberToSpecResidueField u)) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme C S hS)).presheaf
      (fibreOpenPresheafMap G C hS hU hR u hK W ≫
        pullback.fst (yoneda.map (residueSiteMap G C hS hU u hK))
          (yoneda.map (sourceSiteMap G C hS hU hR))) := by
  rw [fibreOpenPresheafMap_comp_fst]
  refine FinitePartChart.presheaf_yoneda_map C S hS _ _ ?_
  have hmap : (BigFppfOver.toScheme C S hS).map
      (fibreOpenSiteMap G C hS hU hR u hK W ≫
        pullback.fst (residueSiteMap G C hS hU u hK) (sourceSiteMap G C hS hU hR)) =
      W.ι ≫ G.source.left.fiberToSpecResidueField u := by
    rw [Functor.map_comp, toScheme_map_siteOpenMap]
    exact fibreOpenImmersion_comp_fst G C hS hU hR u hK W
  rw [hmap]
  exact hWfin

/-- **The pair `(u, Z_u)`** attached to an open `W` of the fibre `F_u` finite over `κ(u)`: the
canonical morphism `Spec κ(u) ⟶ U` together with `W` read as an open subspace of `Spec κ(u) ×_{u, U,
s} R` whose projection to `Spec κ(u)` is finite ([Stacks, Tag 04PC]). -/
def fibreFiniteOpenSubspace
    (hWfin : AlgebraicGeometry.IsFinite (W.ι ≫ G.source.left.fiberToSpecResidueField u)) :
    FiniteOpenSubspace C S hS (G.realization C hS hU hR hP).source
      (schemeSpace (schemeSiteObject C hS (X := residueOver G u) hK)) :=
  finiteOpenSubspaceOfRange' C S hS (G.realization C hS hU hR hP).source
    (schemeSiteObject C hS (X := residueOver G u) hK)
    (fibreOpenSite G C hS hU hR u hK W)
    (ObjectProperty.homMk (yoneda.map (residueSiteMap G C hS hU u hK)))
    (fibreOpenPresheafMap G C hS hU hR u hK W)
    (mono_fibreOpenPresheafMap G C hS hU hR u hK W)
    (isOpenImmersion_fibreOpenPresheafMap G C hS hU hR u hK W)
    (presheaf_isFinite_fibreOpenPresheafMap G C hS hU hR u hK W hWfin)

variable (hW : ∀ x : G.source.left.fiber u,
  x ∈ W ↔ G.target.left (G.source.left.fiberι u x) = u)

/-! ### The point of the finite part over the residue field point -/

/-- The pair `(u, Z_u)` read as a `Spec κ(u)`-valued section of the finite part of the source,
through the bijection `finiteOpenSubspaceEquiv` ([Stacks, Tag 04PE]). -/
def fibrePresheafSection
    (hWfin : AlgebraicGeometry.IsFinite (W.ι ≫ G.source.left.fiberToSpecResidueField u)) :
    (finiteOpenSubspacePresheaf C S hS (G.realization C hS hU hR hP).source).toFunctor.obj
      (Opposite.op (schemeSiteObject C hS (X := residueOver G u) hK)) :=
  yonedaEquiv ((finiteOpenSubspaceEquiv C S hS (G.realization C hS hU hR hP).source
    (schemeSpace (schemeSiteObject C hS (X := residueOver G u) hK))).1.symm
    (fibreFiniteOpenSubspace G C hS hU hR u hK hP W hWfin))

/-- That section of the finite part lies over the canonical morphism `Spec κ(u) ⟶ U`. -/
theorem baseMap_fibrePresheafSection
    (hWfin : AlgebraicGeometry.IsFinite (W.ι ≫ G.source.left.fiberToSpecResidueField u)) :
    (finiteOpenSubspacePresheaf C S hS (G.realization C hS hU hR hP).source).baseMap.app
        (Opposite.op (schemeSiteObject C hS (X := residueOver G u) hK))
        (fibrePresheafSection G C hS hU hR u hK hP W hWfin) =
      residueSiteMap G C hS hU u hK := by
  have h := finiteOpenSubspaceEquiv_toBase (G.realization C hS hU hR hP).source
    ((finiteOpenSubspaceEquiv C S hS (G.realization C hS hU hR hP).source
      (schemeSpace (schemeSiteObject C hS (X := residueOver G u) hK))).1.symm
      (fibreFiniteOpenSubspace G C hS hU hR u hK hP W hWfin))
  rw [Equiv.apply_symm_apply] at h
  have h2 := congrArg (fun k => k.app
    (Opposite.op (schemeSiteObject C hS (X := residueOver G u) hK))
    (𝟙 (schemeSiteObject C hS (X := residueOver G u) hK))) h
  exact h2.symm.trans (Category.id_comp (residueSiteMap G C hS hU u hK))

end Fibre

end AlgebraicGeometry.Space

end
