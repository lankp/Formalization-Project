/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ProperClosedSubsetBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ClosedPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubset
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change of a closed subset that is proper over the base

Let `X' = X ×_Y Y'` with `X ⟶ Y` locally of finite type, and let `T` be a closed subset of `|X|`
that is proper over `Y`. Then the inverse image of `T` in `|X'|` is closed and proper over `Y'`.

## References

* [Stacks Project, Tag 0CZF](https://stacks.math.columbia.edu/tag/0CZF)
* [Stacks Project, Tag 0EP6](https://stacks.math.columbia.edu/tag/0EP6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

add_to_stacks 0CZF "closedness" AlgebraicGeometry.Space.isClosed_preimage_pointsMap

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `X' = X ×_Y Y'` and let `Z` be a subsheaf of `X` that is an algebraic space proper over
`Y`. Then its inverse image in `X'` is an algebraic space proper over `Y'`. -/
private theorem isAlgebraicSpace_and_isProper_preimage {X' X Y' Y : AlgebraicSpaces B S hS}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (Z : Subfunctor X.1) (hZ : IsAlgebraicSpace B S hS Z.toFunctor)
    (hproper : IsProper B S hS (Z.ι ≫ f.hom)) :
    IsAlgebraicSpace B S hS (Z.preimage g'.hom).toFunctor ∧
      IsProper B S hS ((Z.preimage g'.hom).ι ≫ f'.hom) := by
  have hsq := Subfunctor.isPullback_preimage g'.hom Z
  have hQ : IsAlgebraicSpace B S hS (Z.preimage g'.hom).toFunctor :=
    isAlgebraicSpace_of_isPullback hZ X'.property X.property.isSheaf
      X.property.diagonal_representable hsq
  have hpull : IsPullback
      (ObjectProperty.homMk (Z.fromPreimage g'.hom) :
        (⟨_, hQ⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Z.toFunctor, hZ⟩)
      (ObjectProperty.homMk (Z.preimage g'.hom).ι) (ObjectProperty.homMk Z.ι) g' :=
    IsPullback.of_map_of_faithful
      (F := ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦
        IsAlgebraicSpace B S hS F)) hsq
  exact ⟨hQ, (isProper_isStableUnderBaseChange B S hS).of_isPullback (hpull.paste_vert sq) hproper⟩

/-- Let `X' = X ×_Y Y'` with `X ⟶ Y` locally of finite type, and let `T` be a closed subset of `|X|`
that is proper over `Y`. Then the inverse image of `T` in `|X'|` is proper over `Y'`. -/
@[stacks 0CZF "properness"]
theorem isProperOver_preimage {X' X Y' Y : AlgebraicSpaces B S hS}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (hf : IsLocallyOfFiniteType B S hS f.hom)
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hproper : IsProperOver B S hS X.property Y.property f.hom hf T hT) :
    IsProperOver B S hS X'.property Y'.property f'.hom
      ((isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq hf)
      (pointsMap B S hS X'.1 g'.hom ⁻¹' T)
      (isClosed_preimage_pointsMap B S hS X'.property X.property g'.hom hT) := by
  have hT' := isClosed_preimage_pointsMap B S hS X'.property X.property g'.hom hT
  let Z := reducedClosedSubspace B S hS X.1 X.property T hT
  let Z' := reducedClosedSubspace B S hS X'.1 X'.property _ hT'
  obtain ⟨hQ, hQproper⟩ := isAlgebraicSpace_and_isProper_preimage B S hS sq Z
    (isAlgebraicSpace_reducedClosedSubspace B S hS X.1 X.property T hT) hproper
  have hrange : Set.range (pointsMap B S hS Z'.toFunctor (Z'.ι ≫ g'.hom)) ⊆ T := by
    rw [pointsMap_comp, Set.range_comp, range_pointsMap_ι_reducedClosedSubspace]
    exact Set.image_preimage_subset _ _
  obtain ⟨u, hu⟩ := (exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset B S hS
    X.1 X.property T hT (isAlgebraicSpace_reducedClosedSubspace B S hS X'.1 X'.property _ hT')
    (hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X'.1 X'.property _ hT')
    (Z'.ι ≫ g'.hom)).2 hrange
  have hsq := Subfunctor.isPullback_preimage g'.hom Z
  exact isProperOver_of_isProper_ι_comp B S hS X'.property Y'.property f'.hom _ _ hT'
    (Z.preimage g'.hom) hQ hQproper (hsq.lift u _ hu) (hsq.lift_snd u _ hu)

end AlgebraicGeometry.Space

end
