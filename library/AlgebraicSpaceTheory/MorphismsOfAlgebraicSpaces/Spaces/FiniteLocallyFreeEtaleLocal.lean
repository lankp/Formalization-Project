/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteLocallyFreeEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.FiniteFpqcLocalAtTarget
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcLocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange

/-!
# Finite locally free morphisms and étale charts

A representable morphism of algebraic spaces is finite locally free of rank `r` if and only if its
base change to a surjective étale chart of the target is (Stacks 03ZW). This holds for every
property of morphisms of schemes that is local on the target, descends and has effective descent.

## References

* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
* [Stacks Project, Tag 02VO](https://stacks.math.columbia.edu/tag/02VO)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03MD](https://stacks.math.columbia.edu/tag/03MD)
* [Stacks Project, Tag 03ZU](https://stacks.math.columbia.edu/tag/03ZU)
* [Stacks Project, Tag 03ZV](https://stacks.math.columbia.edu/tag/03ZV)
* [Stacks Project, Tag 03ZW](https://stacks.math.columbia.edu/tag/03ZW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Finite locally free morphisms of schemes -/

/-- A finite locally free morphism of schemes is finite. -/
theorem isFiniteLocallyFree_le_isFinite :
    (@DCAG.Morphisms.IsFiniteLocallyFree.{u} : MorphismProperty Scheme.{u}) ≤
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u}) :=
  fun _ _ f hf ↦
    ((DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      f).mp hf).1

/-- A finite locally free morphism of schemes of rank `r` is finite. -/
theorem isFiniteLocallyFreeOfRank_le_isFinite (r : ℕ) :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r ≤
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u}) :=
  fun _ _ f hf ↦
    have _ : DCAG.Morphisms.IsFiniteLocallyFreeOfRank f r := hf
    isFiniteLocallyFree_le_isFinite.{u} _ _ f
      (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f r)

/-- Being finite locally free of rank `r` descends along fppf coverings. -/
theorem isFiniteLocallyFreeOfRank_descendsAlong_fppf (r : ℕ) :
    MorphismProperty.DescendsAlong
      (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r)
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have _ := DCAG.Morphisms.isFiniteLocallyFreeOfRank_descendsAlong.{u} r
  _root_.AlgebraicGeometry.descendsAlong_fppf_of_descendsAlong_fpqc _

/-- The source of a finite locally free morphism to an affine scheme is affine. -/
theorem isAffine_of_isFiniteLocallyFree {Z W : Scheme.{u}} (p : W ⟶ Z)
    (hp : DCAG.Morphisms.IsFiniteLocallyFree p) (hZ : IsAffine Z) : IsAffine W :=
  have _ := hp.toIsAffineHom
  have _ := hZ
  isAffine_of_isAffineHom p

/-- The source of a finite locally free morphism of rank `r` to an affine scheme is affine. -/
theorem isAffine_of_isFiniteLocallyFreeOfRank {r : ℕ} {Z W : Scheme.{u}} (p : W ⟶ Z)
    (hp : DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r p) (hZ : IsAffine Z) :
    IsAffine W :=
  have h : DCAG.Morphisms.IsFiniteLocallyFreeOfRank p r := hp
  isAffine_of_isFiniteLocallyFree p h.isFiniteLocallyFree hZ

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Effective descent along a surjective étale morphism -/

/-- Finite locally free morphisms of rank `r` have effective descent along surjective étale
morphisms (Stacks 03I2). -/
theorem isEffectiveDescentAlongSurjectiveEtale_isFiniteLocallyFreeOfRank (r : ℕ) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS
      (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r) :=
  have _ := isFiniteLocallyFreeOfRank_descendsAlong_fppf.{u} r
  isEffectiveDescentAlongSurjectiveEtale_of_le
    (isEffectiveDescentAlongSurjectiveEtale_isFinite B S hS)
    (isFiniteLocallyFreeOfRank_le_isFinite.{u} r)

/-! ### Properties that are étale local on the target -/

/-- Let `Q` be a property of morphisms of schemes that is local on the target, implies that the
morphism is affine, descends along fppf coverings and has effective descent. A morphism of algebraic
spaces is representable with property `Q` if and only if its base change to some surjective étale
chart of the target is. -/
@[stacks 03ZW "(1) and (3), for a property of morphisms with effective descent"]
theorem presheaf_iff_exists_etaleChart
    {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hQ : IsZariskiLocalAtTarget Q)
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS Q)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f ↔
      ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g) := by
  refine ⟨fun hf ↦ ?_, fun ⟨V, g, hs, he, h₃⟩ ↦
    presheaf_of_holdsOnAffineBaseChange_of_isAlgebraicSpace B S hS hQ hX hY
      (HoldsOnAffineBaseChange.of_etaleChart B S hS hQ hQaff hdesc hX hY hs he
        (HoldsOnAffineBaseChange.of_presheaf hQaff h₃))⟩
  have _ := MorphismProperty.relative_isStableUnderBaseChange
    (F := yoneda (C := BigFppfOver B S hS)) (Q.inverseImage (BigFppfOver.toScheme B S hS))
  obtain ⟨V, g, hs, he⟩ := hY.exists_atlas
  exact ⟨V, g, hs, he,
    MorphismProperty.of_isPullback (P := (Q.inverseImage
      (BigFppfOver.toScheme B S hS)).presheaf) (IsPullback.of_hasPullback f g) hf⟩

/-- Let `Q` be as in `presheaf_iff_exists_etaleChart` and stable under base change. A representable
morphism has property `Q` if and only if its base change to a given surjective étale chart has it.
-/
theorem presheaf_iff_of_surjectiveEtaleChart
    {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso] [Q.IsStableUnderBaseChange]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hQ : IsZariskiLocalAtTarget Q)
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS Q)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f)
    {A : BigFppfOver B S hS} {a : yoneda.obj A ⟶ Y}
    (hs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f ↔
      Q ((BigFppfOver.toScheme B S hS).map (hf.snd a)) := by
  refine ⟨fun h ↦ h.property a (hf.fst a) (hf.snd a) (hf.isPullback a), fun h ↦ ?_⟩
  have hsq : ((IsPullback.of_hasPullback f a).isoIsPullback _ _ (hf.isPullback a)).hom ≫
      yoneda.map (hf.snd a) = pullback.snd f a :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  refine (presheaf_iff_exists_etaleChart B S hS hQ hQaff hdesc hX hY f).2 ⟨A, a, hs, he, ?_⟩
  rw [← hsq]
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS Q (hf.snd a)).2 h)

/-! ### Charts that are surjective on points -/

/-- Let `Q` be as in `presheaf_iff_of_surjectiveEtaleChart`. A representable morphism has property
`Q` if and only if its base change to a given étale chart that is surjective on points has it. -/
theorem presheaf_iff_of_etaleChart_surjectiveOnPoints
    {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso] [Q.IsStableUnderBaseChange]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hQ : IsZariskiLocalAtTarget Q)
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS Q)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f)
    {A : BigFppfOver B S hS} {a : yoneda.obj A ⟶ Y}
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hasurj : Function.Surjective (pointsMap B S hS (yoneda.obj A) a)) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f ↔
      Q ((BigFppfOver.toScheme B S hS).map (hf.snd a)) :=
  presheaf_iff_of_surjectiveEtaleChart B S hS hQ hQaff hdesc hX hY hf
    ((presheafSurjective_iff_isSurjective B S hS (isAlgebraicSpace_yoneda B S hS A) hY a
      he.rep).2 hasurj) he

/-- A representable morphism of algebraic spaces is finite locally free of rank `r` if and only if
its base change to an étale chart that is surjective on points is (Stacks 03ZW). -/
theorem isFiniteLocallyFreeOfRank_presheaf_iff_of_etaleChart_surjectiveOnPoints (r : ℕ)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f)
    {A : BigFppfOver B S hS} {a : yoneda.obj A ⟶ Y}
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hasurj : Function.Surjective (pointsMap B S hS (yoneda.obj A) a)) :
    (MorphismProperty.inverseImage
        (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r)
        (BigFppfOver.toScheme B S hS)).presheaf f ↔
      DCAG.Morphisms.IsFiniteLocallyFreeOfRank
        ((BigFppfOver.toScheme B S hS).map (hf.snd a)) r :=
  have _ := isFiniteLocallyFreeOfRank_descendsAlong_fppf.{u} r
  presheaf_iff_of_etaleChart_surjectiveOnPoints B S hS inferInstance
    (fun p hp hZ ↦ isAffine_of_isFiniteLocallyFreeOfRank p hp hZ)
    (isEffectiveDescentAlongSurjectiveEtale_isFiniteLocallyFreeOfRank B S hS r) hX hY hf he
    hasurj

end AlgebraicGeometry.Space

end
