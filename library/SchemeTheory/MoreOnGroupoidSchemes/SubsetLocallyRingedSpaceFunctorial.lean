/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/SubsetLocallyRingedSpaceFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.MoreOnGroupoidSchemes.IntersectionEmbedding
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsRingOnSubsetFunctorial

/-!
# Functoriality of the restriction of a scheme to a subset

## Main definitions

* `AlgebraicGeometry.subsetLocallyRingedSpaceMap`: the morphism `(E', 𝒪_X|_{E'}) ⟶ (E, 𝒪_Y|_E)` of a
  morphism `g : X ⟶ Y` with `g(E') ⊆ E`.

## Main results

* `AlgebraicGeometry.subsetLocallyRingedSpaceMap_comp_toΓSpec`: the morphism `(E, 𝒪_Y|_E) ⟶ Spec
  Γ(E, 𝒪_Y)` is natural.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The morphism of presheafed spaces `(E', 𝒪_X|_{E'}) ⟶ (E, 𝒪_Y|_E)` of a morphism `g : X ⟶ Y` with
`g(E') ⊆ E`. -/
def subsetPresheafedSpaceMap {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Set Y) (E' : Set X)
    (h : E' ⊆ g.base ⁻¹' E) :
    (subsetLocallyRingedSpace X.toLocallyRingedSpace E').toPresheafedSpace ⟶
      (subsetLocallyRingedSpace Y.toLocallyRingedSpace E).toPresheafedSpace where
  base := subsetBaseMap g E E' h
  c := (inverseImageSheafMap g E E' h).hom

/-- `subsetPresheafedSpaceMap` respects the morphisms to `X` and `Y`. -/
lemma subsetPresheafedSpaceMap_comp_ofSubset {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Set Y)
    (E' : Set X) (h : E' ⊆ g.base ⁻¹' E) :
    subsetPresheafedSpaceMap g E E' h ≫ ofSubset Y.toLocallyRingedSpace E =
      ofSubset X.toLocallyRingedSpace E' ≫ g.toLRSHom.toHom := by
  refine PresheafedSpace.ext _ _ rfl ?_
  change (subsetPresheafedSpaceMap g E E' h ≫ ofSubset Y.toLocallyRingedSpace E).c ≫
      Functor.whiskerRight (𝟙 _) _ = _
  rw [Functor.whiskerRight_id']
  exact (Category.comp_id _).trans (congrArg (fun z : Y.toSheafedSpace.sheaf ⟶ _ ↦ z.hom)
    (unit_comp_inverseImageSheafMap g E E' h))

/-- The homomorphism of stalks of `subsetPresheafedSpaceMap` is that of `g`. -/
lemma stalkMap_subsetPresheafedSpaceMap {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Set Y)
    (E' : Set X) (h : E' ⊆ g.base ⁻¹' E) (x : E') :
    (ofSubset Y.toLocallyRingedSpace E).stalkMap ((subsetPresheafedSpaceMap g E E' h).base x) ≫
        (subsetPresheafedSpaceMap g E E' h).stalkMap x =
      g.toLRSHom.toHom.stalkMap x.1 ≫ (ofSubset X.toLocallyRingedSpace E').stalkMap x := by
  have H1 := PresheafedSpace.stalkMap.comp (subsetPresheafedSpaceMap g E E' h)
    (ofSubset Y.toLocallyRingedSpace E) x
  have H2 := PresheafedSpace.stalkMap.comp (ofSubset X.toLocallyRingedSpace E')
    g.toLRSHom.toHom x
  have H := PresheafedSpace.stalkMap.congr_hom _ _
    (subsetPresheafedSpaceMap_comp_ofSubset g E E' h) x
  refine H1.symm.trans (H.trans ?_)
  change (𝟙 _ : _ ⟶ _) ≫ _ = _
  exact (Category.id_comp _).trans H2

/-- The homomorphisms of stalks of `subsetPresheafedSpaceMap` are local. -/
lemma isLocalHom_stalkMap_subsetPresheafedSpaceMap {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Set Y)
    (E' : Set X) (h : E' ⊆ g.base ⁻¹' E) (x : E') :
    IsLocalHom ((subsetPresheafedSpaceMap g E E' h).stalkMap x).hom := by
  have hY := isIso_ofSubset_stalkMap Y.toLocallyRingedSpace E
    ((subsetPresheafedSpaceMap g E E' h).base x)
  have hX := isIso_ofSubset_stalkMap X.toLocallyRingedSpace E' x
  have hsurj := (ConcreteCategory.bijective_of_isIso
    ((ofSubset Y.toLocallyRingedSpace E).stalkMap
      ((subsetPresheafedSpaceMap g E E' h).base x))).2
  have hlocX := isLocalHom_of_isIso ((ofSubset X.toLocallyRingedSpace E').stalkMap x)
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hsurj a
  have key : ((subsetPresheafedSpaceMap g E E' h).stalkMap x).hom
        ((((ofSubset Y.toLocallyRingedSpace E).stalkMap
          ((subsetPresheafedSpaceMap g E E' h).base x)).hom) b) =
      (((ofSubset X.toLocallyRingedSpace E').stalkMap x).hom)
        (((g.toLRSHom.toHom.stalkMap x.1).hom) b) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (stalkMap_subsetPresheafedSpaceMap g E E' h x)) b
  rw [key] at ha
  have h1 : IsUnit (((g.toLRSHom.toHom.stalkMap x.1).hom) b) := hlocX.1 _ ha
  have h2 : IsUnit b :=
    (LocallyRingedSpace.isLocalHomStalkMap g.toLRSHom x.1).1 _ h1
  exact h2.map ((ofSubset Y.toLocallyRingedSpace E).stalkMap
    ((subsetPresheafedSpaceMap g E E' h).base x)).hom

/-- The morphism of locally ringed spaces `(E', 𝒪_X|_{E'}) ⟶ (E, 𝒪_Y|_E)` of a morphism `g : X ⟶ Y`
with `g(E') ⊆ E`. -/
def subsetLocallyRingedSpaceMap {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Set Y) (E' : Set X)
    (h : E' ⊆ g.base ⁻¹' E) :
    subsetLocallyRingedSpace X.toLocallyRingedSpace E' ⟶
      subsetLocallyRingedSpace Y.toLocallyRingedSpace E :=
  ⟨subsetPresheafedSpaceMap g E E' h,
    fun x ↦ isLocalHom_stalkMap_subsetPresheafedSpaceMap g E E' h x⟩

/-- The morphism `(E, 𝒪_Y|_E) ⟶ Spec Γ(E, 𝒪_Y)` is natural in `E ⊆ Y`. -/
lemma subsetLocallyRingedSpaceMap_comp_toΓSpec {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Set Y)
    (E' : Set X) (h : E' ⊆ g.base ⁻¹' E) :
    subsetLocallyRingedSpaceMap g E E' h ≫
        (subsetLocallyRingedSpace Y.toLocallyRingedSpace E).toΓSpec =
      (subsetLocallyRingedSpace X.toLocallyRingedSpace E').toΓSpec ≫
        Spec.locallyRingedSpaceMap (Scheme.sectionsRingOnSubsetMap g E E' h) :=
  identityToΓSpec.naturality (subsetLocallyRingedSpaceMap g E E' h)

end AlgebraicGeometry

end
