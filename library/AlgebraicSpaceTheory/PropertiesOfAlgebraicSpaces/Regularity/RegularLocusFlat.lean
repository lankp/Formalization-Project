/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import SchemeTheory.EtaleCohomology.Curves.GenericFibreStalk

/-!
# The regular locus and base change along flat preimmersions

Let `i : T' ⟶ T` be a flat preimmersion of schemes, for instance an open immersion or the morphism
`Spec 𝒪_{T,t} ⟶ T` at a point `t`.  The base change of `i` along a morphism of schemes `V ⟶ T`
induces isomorphisms on local rings.  Hence, for an algebraic space `Y` over `T`, the algebraic
space `Y ×_T T'` is regular at a point if and only if `Y` is regular at its image.

## Main results

* `DCAG.AlgebraicSpace.exists_isEtale_presentation_of_isPullback`: étale presentations of
  `Y` and `Y ×_T T'`, for every morphism `T' ⟶ T` of schemes.
* `DCAG.AlgebraicSpace.ptsMap_mem_regularLocus_iff_of_isPullback`: the statement above.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 8.1.

## Tags

regular locus, base change, local ring, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace


variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The local ring of a scheme at a point is regular if and only if the local ring of `T` at the
image of the point is, for a flat preimmersion `i : T' ⟶ T` of schemes. -/
theorem ptsMap_representedSpaceMap_mem_regularLocus_iff {T T' : BigFppfOver B S hS} (i : T' ⟶ T)
    [Flat ((BigFppfOver.toScheme B S hS).map i)]
    [IsPreimmersion ((BigFppfOver.toScheme B S hS).map i)] (t : Pts (yonedaSpace B S hS T')) :
    ptsMap (representedSpaceMap B S hS i) t ∈ regularLocus (yonedaSpace B S hS T) ↔
      t ∈ regularLocus (yonedaSpace B S hS T') := by
  obtain ⟨x, rfl⟩ := (pointsEquivScheme B S hS T').symm.surjective t
  have h : ptsMap (representedSpaceMap B S hS i) ((pointsEquivScheme B S hS T').symm x) =
      (pointsEquivScheme B S hS T).symm ((BigFppfOver.toScheme B S hS).map i x) :=
    (pointsEquivScheme_symm_map B S hS i x).symm
  have hT (V : BigFppfOver B S hS) (v : (BigFppfOver.toScheme B S hS).obj V) :
      (pointsEquivScheme B S hS V).symm v ∈ regularLocus (yonedaSpace B S hS V) ↔
        IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) := by
    refine (mem_regularLocus_yonedaSpace_iff V _).trans ?_
    exact iff_of_eq (congrArg
      (fun y ↦ IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk y))
      ((schemePointsHomeomorph_apply ..).trans (pointsToScheme_pointsEquivScheme_symm ..)))
  rw [h, hT, hT]
  have := isIso_stalkMap_of_flat_of_isPreimmersion ((BigFppfOver.toScheme B S hS).map i) x
  let e := (asIso (((BigFppfOver.toScheme B S hS).map i).stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv e, fun _ ↦ IsRegularLocalRing.of_ringEquiv e.symm⟩

/-- The base change `V ×_T T' ⟶ V` of a flat preimmersion `i : T' ⟶ T` of schemes is a flat
preimmersion. -/
private lemma flat_and_isPreimmersion_map_pullback_fst {T T' V : BigFppfOver B S hS} (c : V ⟶ T)
    (i : T' ⟶ T) (hfl : Flat ((BigFppfOver.toScheme B S hS).map i))
    (hpr : IsPreimmersion ((BigFppfOver.toScheme B S hS).map i)) :
    Flat ((BigFppfOver.toScheme B S hS).map (pullback.fst c i)) ∧
      IsPreimmersion ((BigFppfOver.toScheme B S hS).map (pullback.fst c i)) := by
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have sqS := (IsPullback.of_hasPullback c i).map (BigFppfOver.toScheme B S hS)
  exact ⟨MorphismProperty.of_isPullback sqS.flip hfl, MorphismProperty.of_isPullback sqS.flip hpr⟩

/-- **Étale presentations of a base change.**  Let `Y` be an algebraic space over a scheme `T`,
`i : T' ⟶ T` a morphism of schemes and `Y' = Y ×_T T'`.  There are a scheme `V` over `T` and an
étale surjective morphism `a : V ⟶ Y` over `T`, and the base change `b : V ×_T T' ⟶ Y'` of `a` is
étale and surjective. -/
theorem exists_isEtale_presentation_of_isPullback {T T' : BigFppfOver B S hS} (i : T' ⟶ T)
    {Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ yonedaSpace B S hS T} {g : Y' ⟶ Y}
    {f' : Y' ⟶ yonedaSpace B S hS T'} (sq : IsPullback g f' f (representedSpaceMap B S hS i)) :
    ∃ (V : BigFppfOver B S hS) (c : V ⟶ T) (a : yonedaSpace B S hS V ⟶ Y)
      (b : yonedaSpace B S hS (pullback c i) ⟶ Y'),
      IsEtale B S hS a.hom ∧ Function.Surjective (ptsMap a) ∧ IsEtale B S hS b.hom ∧
        Function.Surjective (ptsMap b) ∧ b ≫ f' = representedSpaceMap B S hS (pullback.snd c i) ∧
          IsPullback (representedSpaceMap B S hS (pullback.fst c i)) b a g := by
  obtain ⟨V, a₀, hsurj, het⟩ := Y.2.exists_atlas
  let a : yonedaSpace B S hS V ⟶ Y := ObjectProperty.homMk a₀
  have ha : IsEtale B S hS a.hom := isEtale_of_presheaf_etale B S hS het
  have ha' : Function.Surjective (ptsMap a) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS Y.1 Y.2 V a₀).1 hsurj
  obtain ⟨c, hc⟩ := yoneda.map_surjective (a₀ ≫ f.hom)
  have hc' : representedSpaceMap B S hS c = a ≫ f := ObjectProperty.hom_ext _ hc
  have sqV : IsPullback (representedSpaceMap B S hS (pullback.fst c i))
      (representedSpaceMap B S hS (pullback.snd c i)) (a ≫ f) (representedSpaceMap B S hS i) :=
    hc' ▸ IsPullback.of_map_of_faithful (ObjectProperty.ι _)
      ((IsPullback.of_hasPullback c i).map yoneda)
  let b := sq.lift (representedSpaceMap B S hS (pullback.fst c i) ≫ a)
    (representedSpaceMap B S hS (pullback.snd c i)) ((Category.assoc _ _ _).trans sqV.w)
  have sqb : IsPullback (representedSpaceMap B S hS (pullback.fst c i)) b a g :=
    IsPullback.of_bot (by rwa [sq.lift_snd]) (sq.lift_fst _ _ _).symm sq
  refine ⟨V, c, a, b, ha, ha', isEtale_of_isPullback B S hS _ _ _ _ sqb ha, fun y ↦ ?_,
    sq.lift_snd _ _ _, sqb⟩
  obtain ⟨v, hv⟩ := ha' (ptsMap g y)
  obtain ⟨z, -, hz⟩ := exists_points_of_isPullback B S hS
    (AlgebraicSpaces.isPullback_hom B S hS sqb) v y hv
  exact ⟨z, hz⟩

/-- **Regularity along the base change of a flat preimmersion.**  Let `Y` be an algebraic space over
a scheme `T` and `i : T' ⟶ T` a flat preimmersion of schemes.  Then `Y` is regular at the image of a
point `y` of `Y ×_T T'` if and only if `Y ×_T T'` is regular at `y`. -/
theorem ptsMap_mem_regularLocus_iff_of_isPullback {T T' : BigFppfOver B S hS} (i : T' ⟶ T)
    [hfl : Flat ((BigFppfOver.toScheme B S hS).map i)]
    [hpr : IsPreimmersion ((BigFppfOver.toScheme B S hS).map i)] {Y Y' : AlgebraicSpaces B S hS}
    {f : Y ⟶ yonedaSpace B S hS T} {g : Y' ⟶ Y} {f' : Y' ⟶ yonedaSpace B S hS T'}
    (sq : IsPullback g f' f (representedSpaceMap B S hS i)) (y : Pts Y') :
    ptsMap g y ∈ regularLocus Y ↔ y ∈ regularLocus Y' := by
  obtain ⟨V, c, a, b, ha, -, hb, hb', -, sqb⟩ := exists_isEtale_presentation_of_isPullback i sq
  obtain ⟨_, _⟩ := flat_and_isPreimmersion_map_pullback_fst c i hfl hpr
  obtain ⟨z, rfl⟩ := hb' y
  have h : ptsMap g (ptsMap b z) = ptsMap a (ptsMap (representedSpaceMap B S hS _) z) :=
    (congrFun (pointsMap_comp B S hS _ _ _) z).symm.trans
      ((congrArg (fun k ↦ ptsMap k z) sqb.w.symm).trans (congrFun (pointsMap_comp B S hS _ _ _) z))
  exact (h ▸ ptsMap_mem_regularLocus_iff a ha _).trans
    ((ptsMap_representedSpaceMap_mem_regularLocus_iff _ z).trans
      (ptsMap_mem_regularLocus_iff b hb z).symm)

end DCAG.AlgebraicSpace
