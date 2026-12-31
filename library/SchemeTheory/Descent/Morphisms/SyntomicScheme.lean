/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SyntomicScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement

/-!
# Properties that are syntomic local on the source

A property of morphisms of schemes that is Zariski local on the source and the target and kept by
precomposition with syntomic morphisms is syntomic local on the source if it descends along
surjective syntomic morphisms of affine schemes.

## Main results

* `AlgebraicGeometry.isLocalAtSource_of_affineCriterion`: locality on the source is a statement
  about coverings of affine schemes.
* `AlgebraicGeometry.affine_descent_of_refinement`: descent along a covering with a finite affine
  refinement.
* `AlgebraicGeometry.isLocalAtSource_syntomic_of_affine_descent`: the statement above.

## References

* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Tag 0225](https://stacks.math.columbia.edu/tag/0225)
* [Stacks Project, Tag 0228](https://stacks.math.columbia.edu/tag/0228)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

section Reduction

variable {Q : MorphismProperty Scheme.{u}}

/-- Let `P` be Zariski local on the source and descend along surjective morphisms of affine schemes
in `Q`. If `f` has `P` on the members of a finite affine covering `V` and `∐ V_i ⟶ X` is in `Q`,
then `f` has `P`. -/
theorem affine_descent_of_finite_affineCover (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P]
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (V : Scheme.AffineCover.{w} Q X) [Finite V.I₀] (hV : ∀ i, P (V.f i ≫ f))
    (hAffine : ∀ {X' X Y : Scheme.{u}} [IsAffine X'] [IsAffine X] [IsAffine Y]
      (g : X' ⟶ X) (f : X ⟶ Y), Surjective g → Q g → P (g ≫ f) → P f)
    (hQ : Q (Sigma.desc V.f)) : P f := by
  have hsurj : Surjective (Sigma.desc V.f) :=
    Surjective.sigmaDesc_of_union_range_eq_univ V.cover.iUnion_range
  have hcomp : P (Sigma.desc V.f ≫ f) := by
    have h' : P (Sigma.desc fun i ↦ V.f i ≫ f) :=
      IsZariskiLocalAtSource.sigmaDesc (P := P) hV
    convert h' using 1
    ext i
    simp
  exact hAffine (Sigma.desc V.f) f hsurj hQ hcomp

/-- Let `P` be Zariski local on the source and descend along surjective morphisms of affine schemes
in `Q`. If `f` has `P` on the members of a covering `U`, and `U` has a finite affine refinement `V`
by open immersions with `∐ V_i ⟶ X` in `Q`, then `f` has `P`. -/
theorem affine_descent_of_refinement (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P]
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (U : Scheme.Cover.{v} (Scheme.precoverage Q) X) (V : Scheme.AffineCover.{w} Q X)
    [Finite V.I₀] (r : V.cover.toPreZeroHypercover.Hom U.toPreZeroHypercover)
    (hOpen : ∀ i, IsOpenImmersion (r.h₀ i)) (hU : ∀ i, P (U.f i ≫ f))
    (hAffine : ∀ {X' X Y : Scheme.{u}} [IsAffine X'] [IsAffine X] [IsAffine Y]
      (g : X' ⟶ X) (f : X ⟶ Y), Surjective g → Q g → P (g ≫ f) → P f)
    (hQ : Q (Sigma.desc V.f)) : P f := by
  refine affine_descent_of_finite_affineCover P f V (fun i ↦ ?_) hAffine hQ
  change P (V.cover.f i ≫ f)
  have : IsOpenImmersion (r.h₀ i) := hOpen i
  rw [← r.w₀ i]
  exact IsZariskiLocalAtSource.comp (hU (r.s₀ i)) (r.h₀ i)

/-- If `Q` is given by a property of ring maps and all `f i : X i ⟶ Y` are in `Q`, then so is
`∐ X i ⟶ Y`. -/
theorem sigmaDesc_of_hasRingHomProperty
    {R : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop} [HasRingHomProperty Q R]
    {I : Type v} [Small.{u} I] {X : I → Scheme.{u}} {Y : Scheme.{u}} (f : ∀ i, X i ⟶ Y)
    (h : ∀ i, Q (f i)) : Q (Sigma.desc f) :=
  HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc h

/-- If `P` is Zariski local on the target and `f ≫ v` has `P` for an open immersion `v`, then `f`
has `P`. -/
private theorem of_comp_isOpenImmersion (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] {X Y Z : Scheme.{u}} (f : X ⟶ Y) (v : Y ⟶ Z) [IsOpenImmersion v]
    (h : P (f ≫ v)) : P f :=
  IsZariskiLocalAtTarget.of_isPullback
    (IsPullback.of_horiz_isIso_mono ⟨by simp⟩ : IsPullback (𝟙 _) f (f ≫ v) v) h

/-- Let `P` be Zariski local on the source and the target, and kept by precomposition with the
members of `K`-coverings. Then `P` is local on the source for `K` if this holds for coverings of
affine schemes over affine schemes. -/
theorem isLocalAtSource_of_affineCriterion (P : MorphismProperty Scheme.{u})
    {K : Precoverage Scheme.{u}} [K.IsStableUnderBaseChange]
    [P.RespectsLeft Q] [IsZariskiLocalAtSource P] [IsZariskiLocalAtTarget P]
    (hCoverProp : ∀ {X : Scheme.{u}} (U : K.ZeroHypercover.{u + 1} X) (i), Q (U.f i))
    (hAffine : ∀ {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
      (U : K.ZeroHypercover.{u + 1} X), (∀ i, P (U.f i ≫ f)) → P f) :
    P.IsLocalAtSource K := by
  refine MorphismProperty.IsLocalAtSource.mk_of_iff_of_zeroHypercover fun {X Y} f U ↦ ?_
  refine ⟨fun hf i ↦ MorphismProperty.RespectsLeft.precomp (P := P) (Q := Q)
    (U.toPreZeroHypercover.f i) (hCoverProp U i) f hf, fun h ↦ ?_⟩
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := P) Y.affineCover).2 fun j ↦ ?_
  let v := Y.affineCover.f j
  change P (pullback.snd f v)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) (pullback f v).affineCover]
  intro k
  let w := (pullback f v).affineCover.f k
  let f' : (pullback f v).affineCover.X k ⟶ Y.affineCover.X j := w ≫ pullback.snd f v
  let g : (pullback f v).affineCover.X k ⟶ X := w ≫ pullback.fst f v
  have : IsOpenImmersion g := by dsimp only [g, w]; infer_instance
  let E := U.toPreZeroHypercover
  let U' : K.ZeroHypercover _ :=
    { I₀ := E.I₀
      X i := pullback g (E.f i)
      f i := pullback.fst g (E.f i)
      mem₀ := K.mem_coverings_of_isPullback E.f U.mem₀ g
        (fun i ↦ pullback.fst g (E.f i)) (fun i ↦ pullback.snd g (E.f i))
        (fun i ↦ IsPullback.of_hasPullback g (E.f i)) }
  refine hAffine f' U' fun i ↦ ?_
  let c := pullback.snd g (E.f i)
  have : IsOpenImmersion c := by dsimp only [c]; infer_instance
  refine of_comp_isOpenImmersion P _ v ?_
  have heq : (U'.f i ≫ f') ≫ v = c ≫ E.f i ≫ f := by
    change (pullback.fst g (E.f i) ≫ w ≫ pullback.snd f v) ≫ v = _
    rw [Category.assoc, Category.assoc, ← pullback.condition]
    exact (congrArg _ (Category.assoc _ _ _).symm).trans
      (pullback.condition_assoc (f := g) (g := E.f i) f)
  exact heq ▸ IsZariskiLocalAtSource.comp (h i) c

/-- The coverings by morphisms in a class that is stable under base change are stable under base
change. -/
theorem precoverage_isStableUnderBaseChange (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderBaseChange] : (Scheme.precoverage Q).IsStableUnderBaseChange :=
  inferInstance

end Reduction

/-- A property that is Zariski local on the source and the target, is kept by precomposition with
syntomic morphisms, and descends along surjective syntomic morphisms of affine schemes is syntomic
local on the source. -/
@[stacks 036H "syntomic case"]
theorem isLocalAtSource_syntomic_of_affine_descent (P : MorphismProperty Scheme.{u})
    [P.RespectsLeft (@Syntomic.{u})] [IsZariskiLocalAtSource P] [IsZariskiLocalAtTarget P]
    (hAffine : ∀ {X' X Y : Scheme.{u}} [IsAffine X'] [IsAffine X] [IsAffine Y]
      (g : X' ⟶ X) (f : X ⟶ Y), Surjective g → Syntomic g → P (g ≫ f) → P f) :
    P.IsLocalAtSource (Scheme.precoverage (@Syntomic.{u})) := by
  have := precoverage_isStableUnderBaseChange (@Syntomic.{u})
  refine isLocalAtSource_of_affineCriterion (P := P) (Q := @Syntomic.{u})
    (K := Scheme.precoverage (@Syntomic.{u})) (fun U i ↦ ?_) (fun {X Y} _ _ f U hU ↦ ?_)
  · exact ((Scheme.presieve₀_mem_precoverage_iff U.toPreZeroHypercover).mp U.mem₀).2 i
  · obtain ⟨hcover, hmaps⟩ :=
      (Scheme.presieve₀_mem_precoverage_iff U.toPreZeroHypercover).mp U.mem₀
    have hsyntomicCover : IsSyntomicCovering U.X U.f := by
      refine ⟨hmaps, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
      obtain ⟨i, y, hy⟩ := hcover x
      exact Set.mem_iUnion.mpr ⟨i, ⟨y, hy⟩⟩
    obtain ⟨V, r, hfinite, -, hopen⟩ :=
      exists_finite_affine_standardSyntomic_refinement U.toPreZeroHypercover hsyntomicCover
    have : Finite V.I₀ := hfinite
    exact affine_descent_of_refinement P f
      { __ := U.toPreZeroHypercover, mem₀ := U.mem₀ } V r hopen hU hAffine
      (sigmaDesc_of_hasRingHomProperty (Q := @Syntomic.{u}) V.f V.map_prop)

end AlgebraicGeometry
