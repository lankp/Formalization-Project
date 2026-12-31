/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiFiniteLocusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionBaseChange

/-!
# Quasi-finiteness at a point

Let `f` be a morphism locally of finite type. It is quasi-finite at a point exactly when its
relative dimension there is zero. So quasi-finiteness at a point can be tested on an étale chart and
after base change.

## Main results

* `AlgebraicGeometry.Space.isQuasiFiniteAt_iff_hasRelativeDimensionAt_zero`: relative dimension
  zero.
* `AlgebraicGeometry.Space.isQuasiFiniteAt_pointsMap_iff`: étale charts.
* `AlgebraicGeometry.Space.isQuasiFiniteAt_iff_of_isPullback`: base change.

## References

* [Stacks Project, Tag 03XJ](https://stacks.math.columbia.edu/tag/03XJ)
* [Stacks Project, Tag 04NV](https://stacks.math.columbia.edu/tag/04NV)
* [Stacks Project, Tag 0ABM](https://stacks.math.columbia.edu/tag/0ABM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism locally of finite type is quasi-finite at a point exactly when its relative dimension
there is zero. -/
theorem isQuasiFiniteAt_iff_hasRelativeDimensionAt_zero
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (x : points B S hS X) :
    IsQuasiFiniteAt B S hS f x ↔ HasRelativeDimensionAt 0 B S hS f x := by
  constructor
  · rintro ⟨U, hU, x', rfl, hqf⟩
    have hι : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf U.ι :=
      presheaf_etale_of_isOpenImmersion B S hS hU.2
    refine (hasRelativeDimensionAt_comp_iff B S hS 0 U.ι f hι hU.1 hY x').mp ?_
    exact (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS (U.ι ≫ f)
      fun U₀ V₀ a b h ha hb hcomm ↦ (hqf U₀ V₀ a b h ha hb hcomm).1).mp hqf x'
  · intro hd
    obtain ⟨x', hx'⟩ : x ∈ Set.range (pointsMap B S hS
        (relativeDimensionZeroLocus B S hS f).toFunctor
        (relativeDimensionZeroLocus B S hS f).ι) := by
      rwa [range_pointsMap_relativeDimensionZeroLocus B S hS f]
    exact ⟨relativeDimensionZeroLocus B S hS f,
      isOpenSubspace_relativeDimensionZeroLocus B S hS hX hY f hf, x', hx',
      isLocallyQuasiFinite_relativeDimensionZeroLocus B S hS hX hY f hf⟩

/-- Let `h : U ⟶ V` be a morphism of étale charts of a morphism `f` locally of finite type. Then `f`
is quasi-finite at the image of a point of `U` exactly when `h` is quasi-finite at the point. -/
theorem isQuasiFiniteAt_pointsMap_iff {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsLocallyOfFiniteType B S hS f) {U V : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X}
    {b : yoneda.obj V ⟶ Y} {h : U ⟶ V}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hcomm : yoneda.map h ≫ b = a ≫ f) (u : (BigFppfOver.toScheme B S hS).obj U) :
    IsQuasiFiniteAt B S hS f
        (pointsMap B S hS (yoneda.obj U) a ((pointsEquivScheme B S hS U).symm u)) ↔
      quasiFiniteAt ((BigFppfOver.toScheme B S hS).map h) u := by
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map h) := hf U V a b h ha hb hcomm
  rw [isQuasiFiniteAt_iff_hasRelativeDimensionAt_zero B S hS hX hY f hf,
    hasRelativeDimensionAt_pointsMap_iff B S hS 0 f U V a b h ha hb hcomm,
    quasiFiniteAt_iff_fiberDimensionAt_eq_zero, WithBot.coe_zero]

/-- Let `p : W ⟶ Z` be the base change of `f : X ⟶ Y`, with projection `q : W ⟶ X`, and `f` locally
of finite type. Then `p` is quasi-finite at a point exactly when `f` is quasi-finite at the image of
the point under `q`. -/
theorem isQuasiFiniteAt_iff_of_isPullback
    {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y} (sq : IsPullback p q g f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (hf : IsLocallyOfFiniteType B S hS f)
    (x' : points B S hS W) :
    IsQuasiFiniteAt B S hS p x' ↔
      IsQuasiFiniteAt B S hS f (pointsMap B S hS W q x') := by
  have hW : IsAlgebraicSpace B S hS W :=
    (isAlgebraicSpace_pullback B S hS g f hZ hX hY).of_iso sq.isoPullback.symm
  have hp : IsLocallyOfFiniteType B S hS p :=
    IsLocallyOfFiniteType.of_isPullback B S hS sq hX hY hf
  rw [isQuasiFiniteAt_iff_hasRelativeDimensionAt_zero B S hS hW hZ p hp x',
    isQuasiFiniteAt_iff_hasRelativeDimensionAt_zero B S hS hX hY f hf
      (pointsMap B S hS W q x'),
    hasRelativeDimensionAt_iff_of_isPullback' B S hS 0 sq hX hY hZ hf x']

end AlgebraicGeometry.Space

end
