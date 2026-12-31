/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.PerfectMorphism
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.PseudoCoherentMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCofinal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.HasFiniteTorDimension
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
public import Preliminaries.Injectives.KInjective.RightAdjointOfExact
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Noetherian

/-!
# Perfect morphisms and finite Tor dimension

Stacks 0686, 0687 and 069C for algebraic spaces: a pseudo-coherent morphism of algebraic spaces of
finite Tor dimension (`Space.HasFiniteTorDimension`, the étale-local form of AxiomMath) is perfect
(`Space.IsPerfect`, Stacks 06BZ).  A morphism locally of finite type with Noetherian target is
pseudo-coherent, so it is perfect if and only if it has finite Tor dimension.

## Main results

* `representedAffineRingCatHom_openSubMap`: the ring map of the restriction of a morphism of the
  site to affine opens.
* `AlgebraicGeometry.Space.HasFiniteTorDimension.hasFiniteTorDimensionRingHom_appLE`: the ring maps
  on affine opens of étale charts have finite Tor dimension.
* `isPerfect_of_isPseudoCoherent_of_hasFiniteTorDimension`: a pseudo-coherent morphism of finite Tor
  dimension is perfect.
* `isPerfect_of_hasFiniteTorDimension`: for a morphism locally of finite type with Noetherian
  target, finite Tor dimension implies perfect.
* `hasFiniteTorDimension_of_isPerfect`: perfect implies finite Tor dimension.
* `isPerfect_iff_hasFiniteTorDimension`: the equivalence, for Noetherian target.

## Implementation notes

The proof uses AxiomMath's `exists_atlas_iff_forall_etale` (Stacks 03E8).

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03E8, 0684, 0686, 0687, 069C, 06BZ.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The ring map on global sections of the restriction of a morphism `g : U ⟶ V` of the site to
open subschemes `W' ⊆ g⁻¹W` and `W` (AxiomMath's `openSubMap`) is `Scheme.Hom.appLE`, up to
the isomorphisms `Γ(W, ⊤) ≅ Γ(V, W)` and `Γ(W', ⊤) ≅ Γ(U, W')`. -/
theorem representedAffineRingCatHom_openSubMap {U V : BigFppfOver B S hS} (g : U ⟶ V)
    (W : ((BigFppfOver.toScheme B S hS).obj V).Opens)
    (W' : ((BigFppfOver.toScheme B S hS).obj U).Opens)
    (e : W' ≤ (BigFppfOver.toScheme B S hS).map g ⁻¹ᵁ W) :
    representedAffineRingCatHom B S hS (openSubMap g W' W e) =
      W.topIso.hom ≫ ((BigFppfOver.toScheme B S hS).map g).appLE W W' e ≫ W'.topIso.inv := by
  simp only [representedAffineRingCatHom, Scheme.Hom.appTop]
  rw [toScheme_map_openSubMap]
  exact Scheme.Hom.resLE_app_top _ e

/-- On a commutative square of étale charts of a morphism of finite Tor dimension, the maps
`Γ(V, W) ⟶ Γ(U, W')` of sections over affine open subschemes have finite Tor dimension. -/
theorem _root_.AlgebraicGeometry.Space.HasFiniteTorDimension.hasFiniteTorDimensionRingHom_appLE
    {X Y : AlgebraicSpaces B S hS} {f : X ⟶ Y} (h : HasFiniteTorDimension f)
    {U V : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X.1} {b : yoneda.obj V ⟶ Y.1} {g : U ⟶ V}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hsq : yoneda.map g ≫ b = a ≫ f.hom)
    (W : ((BigFppfOver.toScheme B S hS).obj V).affineOpens)
    (W' : ((BigFppfOver.toScheme B S hS).obj U).affineOpens)
    (e : W'.1 ≤ (BigFppfOver.toScheme B S hS).map g ⁻¹ᵁ W.1) :
    HasFiniteTorDimensionRingHom (((BigFppfOver.toScheme B S hS).map g).appLE W W' e).hom := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (openSub V W.1)) := W.2
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (openSub U W'.1)) := W'.2
  have hftd := h.hasFiniteTorDimensionRingHom (openSub V W.1) (openSub U W'.1)
    (ObjectProperty.homMk (yoneda.map (openSubHom V W.1) ≫ b))
    (ObjectProperty.homMk (yoneda.map (openSubHom U W'.1) ≫ a)) (openSubMap g W'.1 W.1 e)
    (isEtale_of_presheaf_etale B S hS
      (etale_comp_of_scheme B S hS _ b (etale_toScheme_map_openSubHom B S hS V W.1) hb))
    (isEtale_of_presheaf_etale B S hS
      (etale_comp_of_scheme B S hS _ a (etale_toScheme_map_openSubHom B S hS U W'.1) ha))
    (by
      ext1
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
      change yoneda.map (openSubMap g W'.1 W.1 e) ≫ yoneda.map (openSubHom V W.1) ≫ b = _
      rw [← Category.assoc, ← yoneda.map_comp, openSubMap_comp_openSubHom, yoneda.map_comp,
        Category.assoc, hsq, Category.assoc])
  rw [representedAffineRingCatHom_openSubMap] at hftd
  change HasFiniteTorDimensionRingHom (W.1.topIso.hom ≫
    ((BigFppfOver.toScheme B S hS).map g).appLE W W' e ≫ W'.1.topIso.inv).hom at hftd
  rwa [CommRingCat.hom_comp,
    finiteTorDimensionRingHom_propertyIsLocal.respectsIso.cancel_left_isIso, CommRingCat.hom_comp,
    finiteTorDimensionRingHom_propertyIsLocal.respectsIso.cancel_right_isIso] at hftd

/-- **Stacks 0687 for algebraic spaces**, one direction: a pseudo-coherent morphism `f : X ⟶ Y` of
algebraic spaces of finite Tor dimension is perfect. -/
theorem isPerfect_of_isPseudoCoherent_of_hasFiniteTorDimension {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hpcf : Space.IsPseudoCoherent B S hS f.hom) (h : HasFiniteTorDimension f) :
    Space.IsPerfect B S hS f.hom := by
  intro U V a b g ha hb hsq
  set φ := (BigFppfOver.toScheme B S hS).map g with hφ
  have : PseudoCoherent φ := hpcf U V a b g ha hb hsq
  rw [HasRingHomProperty.iff_appLE (P := @Perfect)]
  intro W W' e
  have hpc : (φ.appLE W W' e).hom.PseudoCoherent :=
    HasRingHomProperty.appLE (P := @PseudoCoherent) φ inferInstance W W' e
  have hftd := h.hasFiniteTorDimensionRingHom_appLE ha hb hsq W W' e
  let _ := (φ.appLE W W' e).hom.toAlgebra
  let D := DCAG.TorAmplitude.canonicalCertifiedDerivedTensoring
    Γ((BigFppfOver.toScheme B S hS).obj V, W)
  exact (Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension D.comparison
    D.isLeftDerived).mpr ⟨hpc, (hasFiniteTorDimensionRingHom_iff_forall _).mp hftd D⟩

/-- **Stacks 0687 / 069C for algebraic spaces**, one direction: a morphism `f : X ⟶ Y` of
algebraic spaces which is locally of finite type and of finite Tor dimension, with `Y` Noetherian,
is perfect. -/
theorem isPerfect_of_hasFiniteTorDimension
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hY : IsNoetherian B S hS Y.1)
    (hft : IsLocallyOfFiniteType B S hS f.hom) (h : HasFiniteTorDimension f) :
    Space.IsPerfect B S hS f.hom :=
  isPerfect_of_isPseudoCoherent_of_hasFiniteTorDimension f
    ((isPseudoCoherent_iff_isLocallyOfFiniteType B S hS Y.2 hY.2.2 f.hom).2 hft) h

/-- **Stacks 0687 / 069C for algebraic spaces**, the other direction: a perfect morphism of
algebraic spaces has finite Tor dimension.  On a commuting square of affine étale charts the
scheme morphism is perfect, so its ring map on global sections is perfect (Stacks 0686), hence of
finite Tor dimension. -/
theorem hasFiniteTorDimension_of_isPerfect {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (h : Space.IsPerfect B S hS f.hom) : HasFiniteTorDimension f where
  hasFiniteTorDimensionRingHom V V' _ _ b c g₀ hb hc hsq := by
    have hP : Perfect ((BigFppfOver.toScheme B S hS).map g₀) :=
      h V' V c.hom b.hom g₀ ((isEtale_iff_presheaf_of_yoneda B S hS c.hom).1 hc)
        ((isEtale_iff_presheaf_of_yoneda B S hS b.hom).1 hb) (congrArg (fun k ↦ k.hom) hsq)
    rw [HasRingHomProperty.iff_of_isAffine (P := @Perfect)] at hP
    let _ := (representedAffineRingCatHom B S hS g₀).hom.toAlgebra
    exact (hasFiniteTorDimensionRingHom_iff_forall _).mpr fun D ↦
      Algebra.Perfect.moduleHasFiniteTorDimension (h := hP) D.comparison D.isLeftDerived

/-- **Stacks 0687 / 069C for algebraic spaces**: a morphism `f : X ⟶ Y` of algebraic spaces,
locally of finite type, with `Y` Noetherian, is perfect if and only if it has finite Tor
dimension. -/
theorem isPerfect_iff_hasFiniteTorDimension
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hY : IsNoetherian B S hS Y.1)
    (hft : IsLocallyOfFiniteType B S hS f.hom) :
    Space.IsPerfect B S hS f.hom ↔ HasFiniteTorDimension f :=
  ⟨hasFiniteTorDimension_of_isPerfect f, isPerfect_of_hasFiniteTorDimension f hY hft⟩

end DCAG.Duality
