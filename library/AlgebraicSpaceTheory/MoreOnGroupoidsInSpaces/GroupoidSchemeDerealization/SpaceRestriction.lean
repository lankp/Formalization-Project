/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidSchemeDerealization/SpaceRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceOfRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Arrows
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidRestriction.Composition
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeRealization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae

/-!
# Represented algebraic spaces and restrictions of groupoids in algebraic spaces

The space-level half of the de-realization in
`StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeDerealization`:

* facts about groupoids in functors: `Deformation.GroupoidInFunctors.left_inverse_unique`,
  `Deformation.GroupoidInFunctors.compose_source` and `compose_target`;
* the algebraic spaces represented by schemes over `S` which the big fppf site contains, the
  scheme representing a representable presheaf (`AlgebraicGeometry.Space.representingScheme`)
  and the de-realization of a morphism into a represented space
  (`AlgebraicGeometry.Space.derealize`);
* restrictions of a groupoid in algebraic spaces: the composition data, the description of an
  arrow of a restriction by its source, its target and its underlying arrow
  (`AlgebraicGeometry.GroupoidInAlgebraicSpaces.restriction_arrow_ext`), and restriction along a
  morphism precomposed with an isomorphism
  (`AlgebraicGeometry.GroupoidInAlgebraicSpaces.restrictionArrowsCompIso`).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (C : BigFppfSite.{u}) {S : Scheme.{u}} (hS : C.Contains S)

/-- Pullbacks of presheaves on `BigFppfOver B T hT`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_SpaceRestriction
    (B : BigFppfSite.{u}) (T : Scheme.{u}) (hT : B.Contains T) :
    HasPullbacks ((BigFppfOver B T hT)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

/-- Pullbacks of presheaves on `BigFppfOver B T hT`, given directly. -/
local instance (priority := high) hasPullback_presheaf_SpaceRestriction
    (B : BigFppfSite.{u}) (T : Scheme.{u}) (hT : B.Contains T)
    {X Y Z : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_SpaceRestriction B T hT).has_limit _

/-! ### Objects and morphisms of the site are schemes over `S` -/

/-- The big fppf site over `S` contains the scheme over `S` underlying any of its objects. -/
theorem contains_siteToOver_obj (T : BigFppfOver C S hS) :
    C.Contains ((siteToOver C hS).obj T).left :=
  T.left.2

/-- The functor to schemes returns a morphism of schemes over `S` regarded in the site as the
morphism of schemes it came from. -/
theorem toScheme_map_schemeSiteMap_eq {X Y : Over S} (hX : C.Contains X.left)
    (hY : C.Contains Y.left) (f : X ⟶ Y) :
    (BigFppfOver.toScheme C S hS).map (schemeSiteMap C hS hX hY f) = f.left :=
  congrArg (fun m : X ⟶ Y => m.left) (siteToOver_map_schemeSiteMap C hS hX hY f)

/-! ### Algebraic spaces represented by schemes -/

/-- The algebraic space over `S` represented by a scheme over `S` which the site contains. -/
noncomputable abbrev siteSchemeSpace {X : Over S} (hX : C.Contains X.left) :
    AlgebraicSpaces C S hS :=
  ⟨yoneda.obj (schemeSiteObject C hS hX), isAlgebraicSpace_yoneda C S hS _⟩

/-- The morphism of algebraic spaces over `S` represented by a morphism of schemes over `S`
between two schemes which the site contains. -/
noncomputable abbrev siteSchemeSpaceMap {X Y : Over S} (hX : C.Contains X.left)
    (hY : C.Contains Y.left) (f : X ⟶ Y) : siteSchemeSpace C hS hX ⟶ siteSchemeSpace C hS hY :=
  ObjectProperty.homMk (yoneda.map (schemeSiteMap C hS hX hY f))

/-- A morphism of schemes over `S` between two schemes which the site contains is separated
exactly when the morphism of algebraic spaces it represents is. -/
theorem isSeparated_schemeSpaceMap_iff {X Y : Over S} (hX : C.Contains X.left)
    (hY : C.Contains Y.left) (f : X ⟶ Y) :
    IsSeparated C S hS (siteSchemeSpaceMap C hS hX hY f).hom ↔
      AlgebraicGeometry.IsSeparated f.left := by
  have h : (siteSchemeSpaceMap C hS hX hY f).hom = yoneda.map (schemeSiteMap C hS hX hY f) := rfl
  rw [h, isSeparated_yoneda_map_iff C S hS, toScheme_map_schemeSiteMap_eq]
  exact Iff.rfl

/-! ### De-realization of a representable algebraic space -/

variable (F : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u)

/-- The scheme over `S` representing a representable presheaf on the big fppf site over `S`. -/
noncomputable def representingScheme [F.IsRepresentable] : Over S :=
  (siteToOver C hS).obj F.reprX

/-- The site contains the scheme representing a representable presheaf. -/
theorem contains_representingScheme [F.IsRepresentable] :
    C.Contains (representingScheme C hS F).left :=
  contains_siteToOver_obj C hS F.reprX

/-- A representable presheaf on the big fppf site over `S` is the presheaf represented by a
scheme over `S` which the site contains. -/
noncomputable def representingSchemeIso [F.IsRepresentable] :
    F ≅ yoneda.obj (schemeSiteObject C hS (contains_representingScheme C hS F)) :=
  F.reprW.symm

/-- The morphism of schemes over `S` underlying a morphism from a representable presheaf on the
big fppf site over `S` to the presheaf represented by a scheme which the site contains. -/
noncomputable def derealize [F.IsRepresentable] {Y : Over S} (hY : C.Contains Y.left)
    (f : F ⟶ yoneda.obj (schemeSiteObject C hS hY)) : representingScheme C hS F ⟶ Y :=
  (siteToOver C hS).map (yoneda.preimage ((representingSchemeIso C hS F).inv ≫ f))

/-- The morphism of presheaves represented by `AlgebraicGeometry.Space.derealize` is the given
one, read through the identification of its source with its representing scheme. -/
theorem derealize_spec [F.IsRepresentable] {Y : Over S} (hY : C.Contains Y.left)
    (f : F ⟶ yoneda.obj (schemeSiteObject C hS hY)) :
    yoneda.map (schemeSiteMap C hS (contains_representingScheme C hS F) hY
        (derealize C hS F hY f)) = (representingSchemeIso C hS F).inv ≫ f := by
  change yoneda.map (yoneda.preimage ((representingSchemeIso C hS F).inv ≫ f)) = _
  exact yoneda.map_preimage _

/-- An étale morphism out of an algebraic space identified with a represented presheaf is étale
after every representable base change. -/
theorem presheaf_etale_of_isEtale_iso {T : BigFppfOver C S hS}
    {H : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (e : yoneda.obj T ≅ F) (f : F ⟶ H)
    (hf : IsEtale C S hS f) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme C S hS)).presheaf (e.hom ≫ f) := by
  refine hf T e.hom ?_
  have hid := (presheaf_yoneda_map_iff C S hS
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange (𝟙 T)).2 inferInstance
  have h := MorphismProperty.RespectsIso.postcomp
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme C S hS))) e.hom (𝟙 (yoneda.obj T)) (by simpa using hid)
  simpa using h

/-! ### Transport of cartesian squares along isomorphisms of the cospan -/

/-- A cartesian square stays cartesian after composing each leg of its cospan with an
isomorphism. -/
theorem isPullback_comp_iso {𝒞 : Type*} [Category 𝒞] {W W' Z Z' Y P : 𝒞}
    {l : P ⟶ W'} {r : P ⟶ Z'} {f : W' ⟶ Y} {g : Z' ⟶ Y}
    (h : IsPullback l r f g) (i : W ≅ W') (j : Z ≅ Z') :
    IsPullback (l ≫ i.inv) (r ≫ j.inv) (i.hom ≫ f) (j.hom ≫ g) := by
  have w : (l ≫ i.inv) ≫ i.hom ≫ f = (r ≫ j.inv) ≫ j.hom ≫ g := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact h.w
  refine IsPullback.of_isLimit (c := PullbackCone.mk (l ≫ i.inv) (r ≫ j.inv) w)
    (PullbackCone.isLimitAux' _ fun s => ?_)
  have hs : (s.fst ≫ i.hom) ≫ f = (s.snd ≫ j.hom) ≫ g := by
    have hc := s.condition
    simp only [Category.assoc] at hc ⊢
    exact hc
  refine ⟨h.lift (s.fst ≫ i.hom) (s.snd ≫ j.hom) hs, ?_, ?_, ?_⟩
  · change h.lift (s.fst ≫ i.hom) (s.snd ≫ j.hom) hs ≫ l ≫ i.inv = s.fst
    rw [← Category.assoc, h.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change h.lift (s.fst ≫ i.hom) (s.snd ≫ j.hom) hs ≫ r ≫ j.inv = s.snd
    rw [← Category.assoc, h.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro m hm₁ hm₂
    replace hm₁ : m ≫ l ≫ i.inv = s.fst := hm₁
    replace hm₂ : m ≫ r ≫ j.inv = s.snd := hm₂
    refine h.hom_ext ?_ ?_
    · rw [h.lift_fst]
      exact (Iso.comp_inv_eq i).1 ((Category.assoc m l i.inv).trans hm₁)
    · rw [h.lift_snd]
      exact (Iso.comp_inv_eq j).1 ((Category.assoc m r j.inv).trans hm₂)

end AlgebraicGeometry.Space

end
