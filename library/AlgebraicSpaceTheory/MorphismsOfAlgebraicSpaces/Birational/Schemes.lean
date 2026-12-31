/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.IsoOverOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeOpenChartCovering
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModificationDomination.RepresentableOpen
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceOfRepresentable
import Preliminaries.Topology.Irreducible.GenericPoints
import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocusCodimensionZero
import SchemeTheory.Varieties.Morphisms.Birational.RestrictOpen
import AlgebraicSpaceTheory.FormalAlgebraicSpaces.PresheafPullbacks
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.SmoothMonomorphismOpenImmersion
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
import Preliminaries.Categories.Monoidal.ActionGroupoid
import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Affine

/-!
# Birational morphisms of schemes and of algebraic spaces

For a proper morphism of Noetherian schemes, the definition of birational morphisms through a dense
open subspace agrees with the one through generic points and local rings (Stacks, Tag 01RO).

## Main results

* `AlgebraicGeometry.isBirational_iff_exists_dense_opens`: a proper morphism of Noetherian schemes
  is birational if and only if it is an isomorphism over a dense open subset with dense inverse
  image.
* `DCAG.AlgebraicSpace.isBirationalHom_schemeSpaceMap_iff`: the comparison.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 8.3.
* [Stacks Project, Tag 01RO](https://stacks.math.columbia.edu/tag/01RO)
* [Stacks Project, Tag 0BAJ](https://stacks.math.columbia.edu/tag/0BAJ)

## Tags

birational morphism, generic point
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A morphism of Noetherian schemes that is an isomorphism over a dense open subset with dense
inverse image is birational: these open subsets contain the generic points of all irreducible
components. -/
theorem isBirational_of_dense_of_isIso [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X)
    (U : X.Opens) (hU : Dense (U : Set X)) (hU' : Dense (f ⁻¹ᵁ U : Set Y)) [IsIso (f ∣_ U)] :
    IsBirational f := by
  have hgen {Z : Scheme.{u}} [IsNoetherian Z] {W : Z.Opens} (hW : Dense (W : Set Z)) {z : Z}
      (hz : z ∈ genericPoints Z) : z ∈ W :=
    NoetherianSpace.mem_of_mem_genericPoints_of_dense W.isOpen hW hz
  have hmem {Z : Scheme.{u}} (W : Z.Opens) (z : W) :
      (z : Z) ∈ genericPoints Z ↔ z ∈ genericPoints W :=
    W.isOpen.isOpenEmbedding_subtypeVal.mem_genericPoints_iff
  let e := (f ∣_ U).homeomorph
  have he (y : f ⁻¹ᵁ U) : (e y).1 = f y.1 := morphismRestrict_base_coe f U y
  refine ⟨⟨fun y hy ↦ ?_, fun y hy y' hy' h ↦ ?_, fun x hx ↦ ?_⟩, fun y hy ↦ ?_⟩
  · exact he ⟨y, hgen hU' hy⟩ ▸ (hmem U _).2 (e.mem_genericPoints
      ((hmem (f ⁻¹ᵁ U) ⟨y, hgen hU' hy⟩).1 hy))
  · exact congrArg Subtype.val (e.injective (a₁ := ⟨y, hgen hU' hy⟩) (a₂ := ⟨y', hgen hU' hy'⟩)
      (Subtype.ext (((he _).trans h).trans (he _).symm)))
  · refine ⟨(e.symm ⟨x, hgen hU hx⟩).1,
      (hmem _ _).2 (e.symm.mem_genericPoints ((hmem U ⟨x, hgen hU hx⟩).1 hx)), ?_⟩
    exact (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hgen hU hx⟩))
  · exact (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
      (morphismRestrictStalkMap f U ⟨y, hgen hU' hy⟩)).mp
      (((isIso_iff_isIso_stalkMap (f ∣_ U)).mp inferInstance).2 ⟨y, hgen hU' hy⟩)

/-- **A proper morphism of Noetherian schemes is birational if and only if it is an isomorphism
over a dense open subset with dense inverse image.** -/
theorem isBirational_iff_exists_dense_opens [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X)
    [IsProper f] : IsBirational f ↔ ∃ U : X.Opens, Dense (U : Set X) ∧
      Dense (f ⁻¹ᵁ U : Set Y) ∧ IsIso (f ∣_ U) := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hU, hU', _⟩ ↦ isBirational_of_dense_of_isIso f U hU hU'⟩
  obtain ⟨U, hU, hf⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational_of_isNoetherian f h
  refine ⟨U, hU, (dense_iff_closure_eq.2 (genericPoints.closure (α := Y))).mono fun y hy ↦ ?_, hf⟩
  exact NoetherianSpace.mem_of_mem_genericPoints_of_dense U.isOpen hU (h.bijOn.mapsTo hy)

end AlgebraicGeometry

namespace DCAG.AlgebraicSpace

open _root_.AlgebraicGeometry AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V T : BigFppfOver B S hS}

/-- Whether the second projection of a cartesian square is an isomorphism does not depend on the
choice of the fibre product. -/
theorem isIso_snd_iff_of_isPullback {C : Type*} [Category* C] {P P' X Y Z : C} {p : P ⟶ X}
    {q : P ⟶ Y} {p' : P' ⟶ X} {q' : P' ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback p q f g)
    (sq' : IsPullback p' q' f g) : IsIso q ↔ IsIso q' := by
  rw [← sq.isoIsPullback_hom_snd _ _ sq', isIso_comp_left_iff]

/-- Let `P` be the fibre product of `f : F ⟶ G` and a monomorphism `i : A ⟶ G`.  The morphism `f` is
an isomorphism over the image of `i` if and only if `P ⟶ A` is an isomorphism. -/
theorem isIso_pullback_snd_range_iff {C : Type*} [Category* C] {P A F G : C ⥤ Type u} {p : P ⟶ F}
    {q : P ⟶ A} {f : F ⟶ G} {i : A ⟶ G} [Mono i] (sq : IsPullback p q f i) :
    IsIso (pullback.snd f (Subfunctor.range i).ι) ↔ IsIso q := by
  have sq' : IsPullback p (q ≫ Subfunctor.toRange i) f (Subfunctor.range i).ι :=
    sq.of_iso (Iso.refl _) (Iso.refl _) (asIso (Subfunctor.toRange i)) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact (isIso_snd_iff_of_isPullback (.of_hasPullback _ _) sq').trans (isIso_comp_right_iff _ _)

/-- A morphism of schemes is an isomorphism over an open subset if and only if the morphism of
algebraic spaces is one over the open subspace. -/
theorem isIso_pullback_snd_subspaceOfOpens_iff (h : V ⟶ T)
    (O : ((BigFppfOver.toScheme B S hS).obj T).Opens) {U : Subfunctor (schemeSpace T).1}
    (hU : subspaceOfOpens B S hS T O = U) :
    IsIso (pullback.snd (schemeSpaceMap h).hom U.ι) ↔
      IsIso ((BigFppfOver.toScheme B S hS).map h ∣_ O) := by
  obtain rfl : Subfunctor.range (yoneda.map (openSubHom T O)) = U :=
    (openSubspaceOfPoints_preimage_pointsToScheme T O).symm.trans hU
  have hO : (BigFppfOver.toScheme B S hS).map (openSubHom T O) = O.ι :=
    toScheme_map_openSubHom B S hS T O
  have sq := isPullback_openSubHomOfRestrict h O
  have : Mono (openSubHom T O) := (BigFppfOver.toScheme B S hS).mono_of_mono_map
    (hO ▸ inferInstanceAs (Mono O.ι))
  refine (isIso_pullback_snd_range_iff (sq.map yoneda)).trans ?_
  rw [isIso_iff_of_reflects_iso, ← isIso_iff_of_reflects_iso _ (BigFppfOver.toScheme B S hS)]
  refine isIso_snd_iff_of_isPullback (p' := ((BigFppfOver.toScheme B S hS).map h ⁻¹ᵁ O).ι)
    (sq.map (BigFppfOver.toScheme B S hS)) ?_
  exact hO ▸ (isPullback_morphismRestrict _ O).flip

/-- An open subset of a scheme is dense if and only if the set of points of the open subspace is. -/
theorem dense_range_subspaceOfOpens_iff (O : ((BigFppfOver.toScheme B S hS).obj T).Opens)
    {U : Subfunctor (schemeSpace T).1} (hU : subspaceOfOpens B S hS T O = U) :
    Dense (Set.range (pointsMap B S hS U.toFunctor U.ι) : Set (Pts (schemeSpace T))) ↔
      Dense (O : Set ((BigFppfOver.toScheme B S hS).obj T)) := by
  subst hU
  exact (iff_of_eq (congrArg Dense (range_pointsMap_subspaceOfOpens B S hS T O))).trans
    (schemePointsHomeomorph B S hS T).isOpenQuotientMap.dense_preimage_iff

/-- The inverse image of an open subset under a morphism of schemes is dense if and only if the
inverse image of the set of points of the open subspace is. -/
theorem dense_preimage_range_subspaceOfOpens_iff (h : V ⟶ T)
    (O : ((BigFppfOver.toScheme B S hS).obj T).Opens) {U : Subfunctor (schemeSpace T).1}
    (hU : subspaceOfOpens B S hS T O = U) :
    Dense (ptsMap (schemeSpaceMap h) ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι)) ↔
      Dense ((BigFppfOver.toScheme B S hS).map h ⁻¹ᵁ O :
        Set ((BigFppfOver.toScheme B S hS).obj V)) := by
  subst hU
  refine (iff_of_eq (congrArg Dense (Set.ext fun y ↦ ?_))).trans
    (schemePointsHomeomorph B S hS V).isOpenQuotientMap.dense_preimage_iff
  exact (iff_of_eq (congrArg (ptsMap (schemeSpaceMap h) y ∈ ·)
    (range_pointsMap_subspaceOfOpens B S hS T O))).trans
    (iff_of_eq (congrArg (· ∈ O) (pointsToScheme_pointsMap_yoneda B S hS h y)))

/-- **Remark 8.3** (`rem:birational-schemes`).  The scheme $\widetilde{X}$ is Noetherian because $h$
is proper.

Source statement: Let $h\colon \widetilde{X} \to X$ be a proper morphism of Noetherian schemes.
Then $h$ is birational in the sense of \Cref{def:birational-morphism} if, and only if, it is
birational in the sense of
\cite[\href{https://stacks.math.columbia.edu/tag/01RO}{Tag 01RO}]{StacksProject}. -/
@[paper Lan26m "rem:birational-schemes"]
theorem isBirationalHom_schemeSpaceMap_iff (h : V ⟶ T)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)] :
    IsBirationalHom (schemeSpaceMap h) ↔
      _root_.AlgebraicGeometry.IsBirational ((BigFppfOver.toScheme B S hS).map h) := by
  have : _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj V) :=
    { LocallyOfFiniteType.isLocallyNoetherian ((BigFppfOver.toScheme B S hS).map h) with
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
        ((BigFppfOver.toScheme B S hS).map h) }
  rw [isBirational_iff_exists_dense_opens]
  constructor
  · rintro ⟨U, hU, hUT, hUV, hUi⟩
    have hO := subspaceOfOpens_opensOfOpenSubspace B S hS T U hU
    exact ⟨_, (dense_range_subspaceOfOpens_iff _ hO).1 hUT,
      (dense_preimage_range_subspaceOfOpens_iff h _ hO).1 hUV,
      (isIso_pullback_snd_subspaceOfOpens_iff h _ hO).1 hUi⟩
  · rintro ⟨O, hOT, hOV, hOi⟩
    exact ⟨subspaceOfOpens B S hS T O, isOpenSubspace_subspaceOfOpens B S hS T O,
      (dense_range_subspaceOfOpens_iff O rfl).2 hOT,
      (dense_preimage_range_subspaceOfOpens_iff h O rfl).2 hOV,
      (isIso_pullback_snd_subspaceOfOpens_iff h O rfl).2 hOi⟩

end DCAG.AlgebraicSpace
