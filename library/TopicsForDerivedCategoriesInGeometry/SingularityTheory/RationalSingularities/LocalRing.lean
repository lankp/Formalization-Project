/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.RationalSingularities.Defs
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpaceYoneda
import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SiteMorphisms
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Schemes
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOver
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Morphisms
import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Isomorphism
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnitPermanence

/-!
# Rings with rational singularities

A ring `A` has rational singularities if `Spec A` has.  Whether a Noetherian scheme of the big fppf
site has rational singularities depends only on the scheme, not on its structure morphism.  So for a
Noetherian ring `A` it does not matter which scheme of the site isomorphic to `Spec A` is taken.

## Main definitions

* `DCAG.DirectImageLocalization.HasRationalSingularitiesRing`: rings with rational
  singularities.

## Main results

* `DCAG.DirectImageLocalization.HasRationalSingularitiesScheme.of_iso`: invariance under
  isomorphisms of schemes.
* `DCAG.DirectImageLocalization.hasRationalSingularitiesRing_iff`: the property of `A` is
  that of every scheme of the site isomorphic to `Spec A`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 8.16.

## Tags

rational singularities, local ring
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A scheme isomorphic to a Noetherian scheme is Noetherian. -/
private theorem isNoetherian_of_iso {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
    (e : X ≅ Y) : _root_.AlgebraicGeometry.IsNoetherian Y where
  toIsLocallyNoetherian := isLocallyNoetherian_of_isOpenImmersion e.inv
  toCompactSpace := e.hom.homeomorph.compactSpace

/-- **Definition 8.16** (`def:rational`), invariance: if `T` has rational singularities and `T'` is
a scheme of the site isomorphic to `T`, not necessarily over `S`, then `T'` has rational
singularities. -/
theorem HasRationalSingularitiesScheme.of_iso {T T' : BigFppfOver B S hS}
    [_root_.AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T)]
    (e : (toScheme B S hS).obj T ≅ (toScheme B S hS).obj T')
    (hT : HasRationalSingularitiesScheme T) : HasRationalSingularitiesScheme T' := by
  obtain ⟨hn, V, h, hV, hp, hb, hu⟩ := hT
  let T₁ : BigFppfOver B S hS := siteObjectOver B S hS T' T.left.property e.hom
  let V₁ : BigFppfOver B S hS := siteObjectOver B S hS T' V.left.property
    ((toScheme B S hS).map h ≫ e.hom)
  let g : (toScheme B S hS).obj V ⟶ (toScheme B S hS).obj T := (toScheme B S hS).map h
  let h₁ : V₁ ⟶ T₁ := siteHomMk B S hS g rfl
  let e₁ : T₁ ⟶ T' := siteMapOver B S hS T' T.left.property e.hom
  have he₁ : IsIso e₁ := by
    have : IsIso ((toScheme B S hS).map e₁) := inferInstanceAs (IsIso e.hom)
    exact isIso_of_reflects_iso e₁ (toScheme B S hS)
  have hp₁ : _root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map h₁) := hp
  have hT₁ : _root_.AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₁) := ‹_›
  have hT' : _root_.AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T') :=
    isNoetherian_of_iso e
  have he : IsIso ((toScheme B S hS).map e₁) := inferInstance
  have hp₂ : _root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map (h₁ ≫ e₁)) := by
    rw [(toScheme B S hS).map_comp]
    infer_instance
  have hu₁ : IsStructureUnitIso (schemeSpaceMap h₁) :=
    (isIso_schemeStructureUnit_iff h₁).1 ((isIso_schemeStructureUnit_iff h).2 hu)
  refine ⟨isNormal_of_iso e.symm, V₁, h₁ ≫ e₁, hV, hp₂,
    (isBirationalHom_schemeSpaceMap_iff _).2 ?_, ?_⟩
  · rw [(toScheme B S hS).map_comp]
    exact .comp (show _root_.AlgebraicGeometry.IsBirational ((toScheme B S hS).map h₁) from
      (isBirationalHom_schemeSpaceMap_iff h).1 hb)
        (isBirational_of_dense_of_isIso _ ⊤ dense_univ dense_univ)
  · have := (isIso_schemeSpaceMap_iff e₁).2 he₁
    rw [schemeSpaceMap_comp]
    exact (hu₁.comp_iff _).2 (isStructureUnitIso_of_isomorphism (asIso (schemeSpaceMap e₁)))

variable (B S hS) in
/-- **Definition 8.16** (`def:rational`) for local rings: the ring `A` has **rational
singularities** if `Spec A` has, that is, if a scheme of the site isomorphic to `Spec A` has
rational singularities.

Source statement: "A quasi-excellent Noetherian local $\mathbb{Q}$-algebra $A$ has rational
singularities if $\operatorname{Spec}(A)$ has rational singularities."

That `A` is local, Noetherian, quasi-excellent and over `ℚ` are hypotheses of the results on this
notion.  The site has to contain a scheme isomorphic to `Spec A`; if it does not, the property is
false.  By `DCAG.DirectImageLocalization.hasRationalSingularitiesRing_iff`, for `A`
Noetherian it does not depend on the scheme of the site isomorphic to `Spec A`. -/
@[paper Lan26m "def:rational" "(local rings)"]
def HasRationalSingularitiesRing (A : Type u) [CommRing A] : Prop :=
  ∃ T : BigFppfOver B S hS, Nonempty ((toScheme B S hS).obj T ≅ Spec (.of A)) ∧
    HasRationalSingularitiesScheme T

/-- A Noetherian ring `A` has rational singularities if and only if a given scheme of the site
isomorphic to `Spec A` has. -/
theorem hasRationalSingularitiesRing_iff {A : Type u} [CommRing A] [IsNoetherianRing A]
    {T : BigFppfOver B S hS} (e : (toScheme B S hS).obj T ≅ Spec (.of A)) :
    HasRationalSingularitiesRing B S hS A ↔ HasRationalSingularitiesScheme T := by
  refine ⟨fun ⟨T', ⟨e'⟩, h⟩ ↦ ?_, fun h ↦ ⟨T, ⟨e⟩, h⟩⟩
  have : _root_.AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T') :=
    isNoetherian_of_iso e'.symm
  exact h.of_iso (e' ≪≫ e.symm)

end DCAG.DirectImageLocalization
