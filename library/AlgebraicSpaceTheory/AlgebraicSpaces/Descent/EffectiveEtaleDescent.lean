/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EffectiveEtaleDescent.lean,
StacksFrontier/AlgebraicGeometry/Descent/FlatChartDescent.lean,
StacksFrontier/AlgebraicGeometry/Descent/SeparatedQuasiFiniteEtaleDescent.lean and
StacksFrontier/AlgebraicGeometry/Descent/StableOpenQuasiFiniteDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleDescent
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Descent of a property along a surjective flat or étale chart

Let `f` be a representable morphism of presheaves on the big fppf site of `S`, and `Q` a
property of morphisms of schemes that descends along surjective flat morphisms locally of finite
presentation.  If the base change of `f` along a surjective étale chart `h_U ⟶ Y` has `Q`, then `f`
has `Q`.

## Main results

* `AlgebraicGeometry.descendsAlong_fppf_of_descendsAlong_fpqc`: fppf descent from fpqc descent.
* `AlgebraicGeometry.Space.presheaf_of_surjectiveFlatChart_of_descendsAlong`,
  `AlgebraicGeometry.Space.presheaf_of_surjectiveEtaleChart_of_descendsAlong`: descent of `Q`.
* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_le`: effective descent for `P`
  implies effective descent for every such `Q ≤ P`.

## References

* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- If a property of morphisms that respects isomorphisms holds for the second projection of one
fibre product of `f` and `g`, then it holds for that of every other. -/
theorem CategoryTheory.MorphismProperty.snd_of_isPullback {C : Type*} [Category C]
    {P : MorphismProperty C} [P.RespectsIso] {W W' X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fst : W ⟶ X} {snd : W ⟶ Y} {fst' : W' ⟶ X} {snd' : W' ⟶ Y} (sq : IsPullback fst snd f g)
    (sq' : IsPullback fst' snd' f g) (h : P snd') : P snd := by
  rw [← sq.isoIsPullback_hom_snd _ _ sq']
  exact MorphismProperty.RespectsIso.precomp _ _ _ h

namespace AlgebraicGeometry

/-- A property of morphisms of schemes that is Zariski local on the target and descends along
surjective flat quasi-compact morphisms descends along surjective flat morphisms locally of finite
presentation.  Mathlib's instance is not found for a concrete property. -/
theorem descendsAlong_fppf_of_descendsAlong_fpqc (P : MorphismProperty Scheme.{u})
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] [IsZariskiLocalAtTarget P] :
    P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  inferInstance

namespace Space

/-- Étale morphisms of schemes satisfy fppf descent. -/
theorem etale_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.DescendsAlong (@Etale.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have : IsZariskiLocalAtTarget (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Etale)
  descendsAlong_fppf_of_descendsAlong_fpqc _

/-- Surjective morphisms of schemes satisfy fppf descent. -/
theorem surjective_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.DescendsAlong (@Surjective.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  descendsAlong_fppf_of_descendsAlong_fpqc _

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `f : X ⟶ Y` be a representable morphism of presheaves, `g : h_U ⟶ Y` a morphism that is
surjective, flat and locally of finite presentation, and `r` the base change of `f` along `g`.  If
`r` has a property `Q` that descends along surjective flat morphisms locally of finite presentation,
then so does `f`. -/
theorem presheaf_of_surjectiveFlatChart_of_descendsAlong
    {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f)
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hfl : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Flat.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hfp : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj U}
    (sq : IsPullback m r f g)
    (hr : (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f := by
  have : MorphismProperty.RespectsIso (Q.inverseImage (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine MorphismProperty.relative_of_snd hf fun a k ↦ ?_
  have hwsq : IsPullback (hs.rep.fst k) (yoneda.map (hs.rep.snd k)) g k := hs.rep.isPullback k
  have hwsurj : Surjective ((BigFppfOver.toScheme B S hS).map (hs.rep.snd k)) :=
    hs.property_snd k
  have hwflat : Flat ((BigFppfOver.toScheme B S hS).map (hs.rep.snd k)) :=
    hfl.property k (hs.rep.fst k) (hs.rep.snd k) hwsq
  have hwlfp : LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map (hs.rep.snd k)) :=
    hfp.property k (hs.rep.fst k) (hs.rep.snd k) hwsq
  have pbC : IsPullback (pullback.fst (hf.snd k) (hs.rep.snd k))
      (pullback.snd (hf.snd k) (hs.rep.snd k)) (hf.snd k) (hs.rep.snd k) :=
    IsPullback.of_hasPullback _ _
  have hbig : IsPullback (yoneda.map (pullback.fst (hf.snd k) (hs.rep.snd k)) ≫ hf.fst k)
      (yoneda.map (pullback.snd (hf.snd k) (hs.rep.snd k))) f
      (hs.rep.fst k ≫ g) := by
    rw [hwsq.w]
    exact (pbC.map yoneda).paste_horiz (hf.isPullback k)
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
    (pbC.map (BigFppfOver.toScheme B S hS)).flip ⟨⟨hwsurj, hwflat⟩, hwlfp⟩
    (hr.property (hs.rep.fst k) _ _ (hbig.of_right' sq))

/-- Let `f : X ⟶ Y` be a representable morphism of presheaves, `g : h_U ⟶ Y` surjective and étale,
and `r` the base change of `f` along `g`.  If `r` has a property `Q` that descends along surjective
flat morphisms locally of finite presentation, then so does `f`. -/
theorem presheaf_of_surjectiveEtaleChart_of_descendsAlong
    {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f)
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj U}
    (sq : IsPullback m r f g)
    (hr : (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f :=
  presheaf_of_surjectiveFlatChart_of_descendsAlong hf hs
    (MorphismProperty.relative_monotone (F := yoneda)
      (fun _ _ _ (_ : Etale _) ↦ (inferInstance : Flat _)) _ he)
    (MorphismProperty.relative_monotone (F := yoneda)
      (fun _ _ _ (_ : Etale _) ↦ (inferInstance : LocallyOfFinitePresentation _)) _ he) sq hr

/-- Assume effective descent for `P` along surjective étale morphisms.  Let `f : X ⟶ Y` be a
morphism of sheaves whose base change along a surjective étale `g : h_U ⟶ Y` has `P` and `Q`, where
`Q` descends along surjective flat morphisms locally of finite presentation.  Then `f` has `Q`. -/
theorem presheaf_of_surjectiveEtaleChart_of_descent
    {P Q : MorphismProperty Scheme.{u}} [P.RespectsIso] [Q.RespectsIso]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS P)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hYs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y) {f : X ⟶ Y}
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hVP : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g))
    (hVQ : (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f :=
  presheaf_of_surjectiveEtaleChart_of_descendsAlong
    (presheaf_of_surjectiveEtaleChart hdesc hX hYs hs he hVP).rep hs he
    (IsPullback.of_hasPullback f g) hVQ

/-- Effective descent for `P` along surjective étale morphisms implies effective descent for every
property `Q ≤ P` that descends along surjective flat morphisms locally of finite presentation. -/
theorem isEffectiveDescentAlongSurjectiveEtale_of_le
    {P Q : MorphismProperty Scheme.{u}} [Q.RespectsIso]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS P) (hQP : Q ≤ P) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS Q := by
  intro X Y f hX hY a c h q hqs hqe A m r sq hr
  have hP := hdesc f hX hY h q hqs hqe m r sq (MorphismProperty.relative_monotone
    (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS) hQP) _ hr)
  exact presheaf_of_surjectiveEtaleChart_of_descendsAlong hP.rep
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hqs)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hqe)
    (sq.of_right' (IsPullback.of_hasPullback f h)) hr

end Space

end AlgebraicGeometry
