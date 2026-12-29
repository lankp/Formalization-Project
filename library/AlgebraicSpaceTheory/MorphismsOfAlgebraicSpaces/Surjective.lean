/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Surjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SurjectivePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute

/-!
# Local criteria for surjectivity of a morphism of algebraic spaces

Surjectivity of a morphism of algebraic spaces over a scheme `S` — surjectivity of the
induced map on the point sets of Stacks 03BU — can be tested after an arbitrary base change
by a scheme, after a base change by an affine scheme only, on a single surjective étale
chart of the target, or on a Zariski covering of the target. It can also be read off a
surjective étale chart of the *source*, or off a surjective morphism between étale charts
of source and target.

For a morphism which is merely representable — with no algebraic-space hypothesis on either
side — surjectivity in the relative sense is already equivalent to surjectivity of the induced
map on points; that equivalence is the second half of this file.

## Main results

* `AlgebraicGeometry.Space.surjective_of_surjective_pointsMap_yoneda_map`: a morphism of the
  big fppf site of `S` which is surjective on the points of the represented presheaves has
  surjective underlying morphism of schemes.
* `AlgebraicGeometry.Space.surjective_iff_pointsMap_surjective_of_representable`: **Stacks
  03MD**, the equivalence of surjectivity and surjectivity on points for a representable
  morphism, with no algebraic-space hypothesis.
  `AlgebraicGeometry.Space.surjective_iff_pointsMap_surjective` is the same equivalence as the
  source states it, carrying the two `IsAlgebraicSpace` hypotheses that the argument does not
  use.

Its substantial implications are isolated as
`AlgebraicGeometry.Space.isSurjective_of_isSurjective_affine_baseChange` — testing
surjectivity on affine base changes suffices — and
`AlgebraicGeometry.Space.exists_pointsMap_eq_of_isSurjective_pullback_snd` — a point of the
base lifts through a surjective base change. The permanence facts they are assembled from are
`AlgebraicGeometry.Space.isSurjective_pullback_snd` and
`AlgebraicGeometry.Space.isSurjective_pullback_fst`, the two projections of a base change of
a surjective morphism, and `AlgebraicGeometry.Space.isEtale_pullback_fst`, the analogue for
étaleness; they are the cases of Stacks 03MH and Stacks 03FU this file needs.

## Implementation notes

The base change of `f : X ⟶ Y` along `g : Z ⟶ Y` is written `pullback.snd f g`, the
projection of the presheaf fibre product `X ×_Y Z` to `Z`; as everywhere in this directory
the fibre product is taken in presheaves on the big fppf site of `S`, and
`AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct` identifies it with the fibre
product in the category of algebraic spaces, which is what the base-change lemma
`AlgebraicGeometry.Space.isSurjective_of_isPullback` of Stacks 03MH is stated for.

Conditions (2), (3), (4) and (6) quantify over schemes in the chosen big fppf site, as
everywhere in this directory. Nothing is lost by that size cutoff: condition (3) is proved
to imply condition (1) using only the spectra of the fields of definition of the points of
`Y`, which lie in the site by construction of
`AlgebraicGeometry.Space.FieldValuedPoint`, and condition (1) implies the others by taking
an étale atlas, which the definition of an algebraic space provides inside the site.

The Zariski covering of condition (7) is a family of open subfunctors as in Stacks 02YY.
The covering produced from surjectivity is the one-member family consisting of the open
subspace cut out by all of the points of the target,
`AlgebraicGeometry.Space.openSubspaceOfPoints`, so no choice is involved.

Representability of a morphism, which is part of surjectivity in the relative sense, is the
only hypothesis the equivalence with surjectivity on points needs. Both directions reduce to a
morphism of schemes in the site, by base changing along a representable morphism — the morphism
out of a field spectrum classifying a given point of the target in one direction, the arbitrary
representable base change that has to be tested in the other. The two halves of the reduced
statement are `AlgebraicGeometry.Space.surjective_pointsMap_yoneda_map` and
`AlgebraicGeometry.Space.surjective_of_surjective_pointsMap_yoneda_map`, and transporting the
second back along the base change is Stacks 03H4,
`AlgebraicGeometry.Space.exists_point_of_isPullback_presheaf`.

For a morphism of schemes in the site, surjectivity on points follows from surjectivity by
Stacks 000R and the residue field at a point of the fibre, while the converse reads a point of
the target as the canonical field-valued point of its residue field, lifts it to a field-valued
point of the source, and takes the underlying scheme point of the lift: equality of the two
classes in the target forces that scheme point to lie over the given one, because a common
field-valued extension of two field-valued points of a scheme witnesses equality of their
image points.

## References

* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03MD](https://stacks.math.columbia.edu/tag/03MD)
* [Stacks Project, Tag 03MF](https://stacks.math.columbia.edu/tag/03MF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Surjectivity and base change -/

section BaseChange

variable {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The presheaf fibre product of two morphisms of algebraic spaces, with its projections, is
cartesian in the category of algebraic spaces. -/
private theorem isPullback_homMk_pullback (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Z ⟶ Y) :
    IsPullback
      (ObjectProperty.homMk (pullback.fst f g) :
        (⟨pullback f g, isAlgebraicSpace_pullback B S hS f g hX hZ hY⟩ :
          AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩)
      (ObjectProperty.homMk (pullback.snd f g) :
        (⟨pullback f g, isAlgebraicSpace_pullback B S hS f g hX hZ hY⟩ :
          AlgebraicSpaces B S hS) ⟶ ⟨Z, hZ⟩)
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk g : (⟨Z, hZ⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩) :=
  AlgebraicSpaces.isPullback_fiberProduct B S hS
    (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
    (ObjectProperty.homMk g : (⟨Z, hZ⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)

/-- A base change of a surjective morphism of algebraic spaces over `S` is surjective, in the
form used by the criteria of Stacks 03MF: the projection `X ×_Y Z ⟶ Z` of the presheaf fibre
product is surjective whenever `f : X ⟶ Y` is.

This is Stacks 03MH, `AlgebraicGeometry.Space.isSurjective_of_isPullback`, transported along
the identification of the presheaf fibre product with the fibre product of algebraic
spaces. -/
theorem isSurjective_pullback_snd (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Z ⟶ Y) (hf : IsSurjective B S hS f) :
    IsSurjective B S hS (pullback.snd f g) :=
  isSurjective_of_isPullback B S hS (isPullback_homMk_pullback B S hS hX hY hZ f g) hf

/-- The other projection of the same fibre product: `X ×_Y Z ⟶ X` is surjective whenever
`g : Z ⟶ Y` is. This is Stacks 03MH applied to the flipped cartesian square. -/
theorem isSurjective_pullback_fst (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Z ⟶ Y) (hg : IsSurjective B S hS g) :
    IsSurjective B S hS (pullback.fst f g) :=
  isSurjective_of_isPullback B S hS (isPullback_homMk_pullback B S hS hX hY hZ f g).flip hg

/-- A base change of an étale morphism of algebraic spaces over `S` is étale, in the form
used by the criteria of Stacks 03MF: the projection `X ×_Y Z ⟶ X` is étale whenever
`g : Z ⟶ Y` is. This is Stacks 03FU applied to the flipped cartesian square. -/
theorem isEtale_pullback_fst (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Z ⟶ Y) (hg : IsEtale B S hS g) :
    IsEtale B S hS (pullback.fst f g) :=
  isEtale_of_isPullback B S hS _ _ _ _
    (isPullback_homMk_pullback B S hS hX hY hZ f g).flip hg

end BaseChange

/-! ### Surjectivity of a representable morphism is surjectivity on points -/

section Representable

/-- A morphism of the big fppf site of `S` which induces a surjection on the points of the
represented presheaves has surjective underlying morphism of schemes.

This is the converse of `AlgebraicGeometry.Space.surjective_pointsMap_yoneda_map`, and the
case of a morphism of schemes of Stacks 03H5. -/
theorem surjective_of_surjective_pointsMap_yoneda_map {U V : BigFppfOver B S hS} (σ : U ⟶ V)
    (h : Function.Surjective (pointsMap B S hS (yoneda.obj U) (yoneda.map σ))) :
    Surjective ((BigFppfOver.toScheme B S hS).map σ) := by
  classical
  refine ⟨fun v ↦ ?_⟩
  obtain ⟨y, hy⟩ := h ((canonicalSiteFieldPoint B S hS V v).class B S hS (yoneda.obj V))
  induction y using Quot.ind with | _ p => ?_
  rw [pointsMap_class] at hy
  refine ⟨schemePoint B S hS U p, ?_⟩
  rw [← schemePoint_map_yoneda B S hS σ p, schemePoint_eq_of_class_eq B S hS V _ _ hy]
  exact canonicalSiteFieldPoint_point B S hS V v

/-- **Stacks 03MD.** A representable morphism of presheaves on the big fppf site of `S` is
surjective — surjective after every representable base change — if and only if the induced map
on points is surjective.

No algebraic-space hypothesis is needed: representability of the morphism, which is part of
surjectivity in the relative sense, is the only one used. -/
@[stacks 03MD]
theorem surjective_iff_pointsMap_surjective_of_representable
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hf : yoneda.relativelyRepresentable f) :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f ↔
      Function.Surjective (pointsMap B S hS F f) := by
  constructor
  · intro hsurj y
    induction y using Quot.ind with | _ q => ?_
    let A : BigFppfOver B S hS := q.siteObject B S hS G
    let g : yoneda.obj A ⟶ G := yonedaEquiv.symm q.value
    have key : FieldValuedPoint.map B S hS (yoneda.obj A) g
        ⟨q.carrier, q.contained, q.toBase, 𝟙 A⟩ = q :=
      congrArg (@FieldValuedPoint.mk B S hS G q.carrier q.field q.contained q.toBase)
        (Equiv.apply_symm_apply yonedaEquiv q.value)
    obtain ⟨x, hx⟩ := surjective_pointsMap_yoneda_map B S hS (hf.snd g)
      (hsurj.property g (hf.fst g) (hf.snd g) (hf.isPullback g))
      (FieldValuedPoint.class B S hS (yoneda.obj A)
        ⟨q.carrier, q.contained, q.toBase, 𝟙 A⟩)
    refine ⟨pointsMap B S hS (yoneda.obj (hf.pullback g)) (hf.fst g) x, ?_⟩
    rw [← pointsMap_comp_apply, (hf.isPullback g).w, pointsMap_comp_apply, hx, pointsMap_class,
      key]
  · intro hpoints
    refine ⟨hf, fun a b g fst snd hsquare ↦
      surjective_of_surjective_pointsMap_yoneda_map B S hS snd fun x ↦ ?_⟩
    obtain ⟨z, hz⟩ := hpoints (pointsMap B S hS (yoneda.obj a) g x)
    obtain ⟨w, -, hw⟩ := exists_point_of_isPullback_presheaf B S hS hsquare z x hz
    exact ⟨w, hw⟩

end Representable

end AlgebraicGeometry.Space

end
