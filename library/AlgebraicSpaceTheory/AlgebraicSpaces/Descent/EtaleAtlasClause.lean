/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleAtlasClause.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Representability of a morphism on an étale chart of its target

## Main results

* `AlgebraicGeometry.Space.presheaf_surjective_and_etale_of_surjectiveEtaleChart`: a morphism of
  sheaves is representable, surjective and étale if its base change along a surjective étale chart
  is separated, locally quasi-finite, surjective and étale.

## References

* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An étale representable morphism of presheaves with a property `P` has the property of being `P`
and locally of finite type. -/
theorem presheaf_inverseImage_inf_locallyOfFiniteType_of_etale
    {P : MorphismProperty Scheme.{u}} {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {h : X ⟶ Y}
    (hP : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf h)
    (hE : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf h) :
    ((P ⊓ @LocallyOfFiniteType.{u}).inverseImage
      (BigFppfOver.toScheme B S hS)).presheaf h := by
  refine ⟨hP.rep, fun _ _ g fst snd sq ↦ ⟨hP.property g fst snd sq, ?_⟩⟩
  have : Etale ((BigFppfOver.toScheme B S hS).map snd) := hE.property g fst snd sq
  infer_instance

/-- Let `f : X ⟶ Y` be a morphism of sheaves and `g : h_U ⟶ Y` a surjective étale morphism.  If the
base change of `f` along `g` is separated, locally quasi-finite, surjective and étale, then `f` is
representable, surjective and étale. -/
theorem presheaf_surjective_and_etale_of_surjectiveEtaleChart
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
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
    (hV : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite :
        MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g))
    (hVs : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g))
    (hVe : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)) :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f :=
  have := surjective_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  have := etale_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  have := isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_isStableUnderBaseChange.{u}
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso
    (P := (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
      MorphismProperty Scheme.{u}))
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Etale.{u})
  have hdesc :=
    isEffectiveDescentAlongSurjectiveEtale_isSeparated_inf_locallyQuasiFinite_inf_lft B S hS
  have hV' := presheaf_inverseImage_inf_locallyOfFiniteType_of_etale hV hVe
  ⟨presheaf_of_surjectiveEtaleChart_of_descent hdesc hX hYs hs he hV' hVs,
    presheaf_of_surjectiveEtaleChart_of_descent hdesc hX hYs hs he hV' hVe⟩

end AlgebraicGeometry.Space
