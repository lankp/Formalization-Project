/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed

/-!
# Base change of proper morphisms of algebraic spaces

The statements are about the category of algebraic spaces over `S`, for an arbitrary cartesian
square.

## Main definitions

* `AlgebraicGeometry.Space.isClosedMorphismProperty`: the closed morphisms.

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_isStableUnderBaseChange`: base change of quasi-compact
  morphisms.
* `AlgebraicGeometry.Space.isFiniteType_isStableUnderBaseChange`: **Stacks 03XH**, base change of
  morphisms of finite type.
* `AlgebraicGeometry.Space.universallyClosed_iff_universally_isClosedMorphism`: the universally
  closed morphisms are those with closed base changes in the category of algebraic spaces.
* `AlgebraicGeometry.Space.isProper_isStableUnderBaseChange`: **Stacks 04WP**, base change of proper
  morphisms.

## References

* [Stacks Project, Tag 03XH](https://stacks.math.columbia.edu/tag/03XH)
* [Stacks Project, Tag 04WP](https://stacks.math.columbia.edu/tag/04WP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Quasi-compactness of morphisms of algebraic spaces is stable under base change. -/
instance isQuasiCompact_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsQuasiCompact B S hS f.hom) where
  of_isPullback sq hg :=
    isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq) hg

/-- **Stacks 03XH.** Being of finite type is stable under base change. -/
@[stacks 03XH "finite type"]
instance isFiniteType_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsFiniteType B S hS f.hom) := by
  have := isLocallyOfFiniteType_isStableUnderBaseChange B S hS
  exact MorphismProperty.IsStableUnderBaseChange.inf
    (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsLocallyOfFiniteType B S hS f.hom)
    (Q := fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsQuasiCompact B S hS f.hom)

/-- An isomorphism is a closed morphism. -/
theorem isClosedMorphism_of_isIso {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) [IsIso f] :
    IsClosedMorphism B S hS f := by
  let _ := pointTopology B S hS X
  let _ := pointTopology B S hS Y
  refine IsClosedMap.of_inverse (continuous_pointsMap B S hS (inv f)) (fun y ↦ ?_) (fun x ↦ ?_)
  · have h := congrFun (pointsMap_comp B S hS Y (inv f) f) y
    rw [IsIso.inv_hom_id, pointsMap_id] at h
    exact h.symm
  · have h := congrFun (pointsMap_comp B S hS X f (inv f)) x
    rw [IsIso.hom_inv_id, pointsMap_id] at h
    exact h.symm

/-- Being a closed morphism, as a property of morphisms of algebraic spaces over `S`. -/
abbrev isClosedMorphismProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsClosedMorphism B S hS f.hom

/-- Closed morphisms are stable under composition with isomorphisms. -/
instance isClosedMorphismProperty_respectsIso :
    (isClosedMorphismProperty B S hS).RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf ↦
      have : IsIso e.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
      IsClosedMorphism.comp B S hS hf (isClosedMorphism_of_isIso B S hS e.hom.hom))
    (fun e _ hf ↦
      have : IsIso e.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
      IsClosedMorphism.comp B S hS (isClosedMorphism_of_isIso B S hS e.hom.hom) hf)

/-- A morphism of algebraic spaces is universally closed if and only if all its base changes in the
category of algebraic spaces are closed. -/
theorem universallyClosed_iff_universally_isClosedMorphism {X T : AlgebraicSpaces B S hS}
    (g : X ⟶ T) :
    UniversallyClosed B S hS g.hom ↔ (isClosedMorphismProperty B S hS).universally g := by
  refine ⟨fun hg Y' T' i₁ i₂ k sq ↦ ?_, fun hg Z hZ k ↦ hg _ _ _
    (AlgebraicSpaces.isPullback_fiberProduct B S hS
      (ObjectProperty.homMk (X := (⟨Z, hZ⟩ : AlgebraicSpaces B S hS)) k) g)⟩
  have hcan : isClosedMorphismProperty B S hS
      (ObjectProperty.homMk (pullback.fst i₂.hom g.hom) :
        AlgebraicSpaces.fiberProduct B S hS i₂ g ⟶ T') :=
    hg T'.obj T'.property i₂.hom
  refine ((isClosedMorphismProperty B S hS).arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (ObjectProperty.homMk (pullback.fst i₂.hom g.hom)))
      (g := Arrow.mk k)
      ((AlgebraicSpaces.isPullback_fiberProduct B S hS i₂ g).isoIsPullback T' X sq)
      (Iso.refl _) ?_)).mp hcan
  exact (AlgebraicSpaces.isPullback_fiberProduct B S hS i₂ g).isoIsPullback_hom_fst T' X sq

/-- **Stacks 04WP.** Proper morphisms of algebraic spaces are stable under base change. -/
@[stacks 04WP]
instance isProper_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsProper B S hS f.hom) := by
  constructor
  rintro X Y Y' T f g f' g' hpb ⟨hsep, hft, huc⟩
  let R : MorphismProperty (BigFppfOver B S hS) :=
    MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)
  have : (MorphismProperty.presheaf R).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange R
  have : (MorphismProperty.presheaf R).RespectsIso :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact ⟨(MorphismProperty.IsStableUnderBaseChange.diagonal
      (P := MorphismProperty.presheaf R)).of_isPullback
        (AlgebraicSpaces.isPullback_hom B S hS hpb) hsep,
    (isFiniteType_isStableUnderBaseChange B S hS).of_isPullback hpb hft,
    (universallyClosed_iff_universally_isClosedMorphism B S hS g').mpr
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb
        ((universallyClosed_iff_universally_isClosedMorphism B S hS g).mp huc))⟩

end AlgebraicGeometry.Space

end
