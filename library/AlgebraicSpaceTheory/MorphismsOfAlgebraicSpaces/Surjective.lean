/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Surjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Preliminaries.Tags.StacksAttribute

/-!
# Surjective morphisms of algebraic spaces

Surjective morphisms and étale morphisms of algebraic spaces are stable under base change. A
representable morphism is surjective if and only if it is surjective on points.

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

/-! ### Base change -/

section BaseChange

variable {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The fibre product of presheaves is the fibre product of algebraic spaces. -/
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

/-- If `X ⟶ Y` is surjective, then so is `X ×_Y Z ⟶ Z`. -/
theorem isSurjective_pullback_snd (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Z ⟶ Y) (hf : IsSurjective B S hS f) :
    IsSurjective B S hS (pullback.snd f g) :=
  isSurjective_of_isPullback B S hS (isPullback_homMk_pullback B S hS hX hY hZ f g) hf

/-- If `Z ⟶ Y` is surjective, then so is `X ×_Y Z ⟶ X`. -/
theorem isSurjective_pullback_fst (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Z ⟶ Y) (hg : IsSurjective B S hS g) :
    IsSurjective B S hS (pullback.fst f g) :=
  isSurjective_of_isPullback B S hS (isPullback_homMk_pullback B S hS hX hY hZ f g).flip hg

/-- If `Z ⟶ Y` is étale, then so is `X ×_Y Z ⟶ X`. -/
theorem isEtale_pullback_fst (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Z ⟶ Y) (hg : IsEtale B S hS g) :
    IsEtale B S hS (pullback.fst f g) :=
  isEtale_of_isPullback B S hS _ _ _ _
    (isPullback_homMk_pullback B S hS hX hY hZ f g).flip hg

end BaseChange

/-! ### Representable morphisms -/

section Representable

/-- A morphism of schemes that is surjective on points in the sense of algebraic spaces is
surjective. -/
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

/-- A representable morphism of presheaves is surjective if and only if it is surjective on points.
-/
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
    obtain ⟨x, hx⟩ := isSurjective_yoneda_map B S hS (hf.snd g)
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
    obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS hsquare z x hz
    exact ⟨w, hw⟩

end Representable

end AlgebraicGeometry.Space

end
