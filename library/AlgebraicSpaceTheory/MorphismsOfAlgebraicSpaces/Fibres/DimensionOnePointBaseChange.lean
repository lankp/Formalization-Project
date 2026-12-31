/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/DimensionOnePointBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChowTwistWitness
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSectionApproximation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GenericTrivialization
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealSheafSmulTop
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SpecGlobalFunctions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AlgebraicGeometry.Spaces.Decent.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidueField
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericallyFinite
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineOfUniversallyClosedSurjection
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DiagonalLocallyOfFiniteType
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FibreDimension
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImmersionDenseOpenInSchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZariskiMainTheoremGeneral
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeDimensionOverPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCofinal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ForkOfTypes
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import SchemeTheory.AlgebraicAndFormalGeometry.FormalCurve.SpaceTower
public import SchemeTheory.Descent.Parasitic.FinitePushforward
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineCoborder
public import SchemeTheory.Varieties.FindingAffineOpens.CommonAffineOpenOfDimensionOnePointsFiniteComponents

/-!
# The dimension of a base change to a scheme with one point

Let `f : X ⟶ Y` be a morphism of finite type of algebraic spaces and `T ⟶ Y` a morphism from a
scheme with one point, for example the spectrum of an Artinian local ring. The dimension of `X ×_Y
T` is the dimension of the fibre of `f` over the image of this point.

## References

* [Stacks Project, Tag 0D4M](https://stacks.math.columbia.edu/tag/0D4M)
* [Stacks Project, Tag 0D4N](https://stacks.math.columbia.edu/tag/0D4N)
* [Stacks Project, Tag 0A4T](https://stacks.math.columbia.edu/tag/0A4T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The dimension of an algebraic space over a scheme with at most one point is the dimension of its
fibre over this point. -/
theorem dimension_eq_fiberDimension_of_subsingleton {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {T : BigFppfOver B S hS}
    (hT : Subsingleton ((BigFppfOver.toScheme B S hS).obj T)) (g : X ⟶ yoneda.obj T)
    (t : points B S hS (yoneda.obj T)) :
    dimension B S hS X hX = fiberDimension B S hS g t := by
  refine le_antisymm (le_sInf fun d hd ↦ iSup_le fun x ↦ ?_)
    (sInf_le fun x _ ↦ ?_)
  · obtain ⟨e, he, hed⟩ := hd x ((pointsEquivScheme B S hS T).injective (Subsingleton.elim _ _))
    rw [(hasRelativeDimensionAt_iff_dimensionAtPoint_eq_of_subsingleton B S hS hX hT g x e).1 he]
    exact hed
  · have hne := dimensionAtPoint_ne_bot B S hS X hX x
    refine ⟨(dimensionAtPoint B S hS X hX x).unbot hne,
      (hasRelativeDimensionAt_iff_dimensionAtPoint_eq_of_subsingleton B S hS hX hT g x _).2
        (WithBot.coe_unbot _ hne).symm, ?_⟩
    rw [WithBot.coe_unbot]
    exact le_iSup (fun z ↦ dimensionAtPoint B S hS X hX z) x

/-- Let `f : X ⟶ Y` be a morphism of finite type of algebraic spaces, `T` a scheme with at most one
point `t`, and `T ⟶ Y` a morphism that maps `t` to the point of `Y` given by `Spec k ⟶ Y`. Then `X
×_Y T` and `Spec k ×_Y X` have the same dimension. -/
theorem dimension_pullback_eq_of_subsingleton {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsFiniteType B S hS f) {T : BigFppfOver B S hS}
    (hT : Subsingleton ((BigFppfOver.toScheme B S hS).obj T)) (c : yoneda.obj T ⟶ Y)
    (t : points B S hS (yoneda.obj T)) (p : FieldValuedPoint B S hS Y)
    (hp : pointsMap B S hS (yoneda.obj T) c t = p.class B S hS Y) :
    dimension B S hS (pullback f c)
        (isAlgebraicSpace_pullback B S hS f c hX (isAlgebraicSpace_yoneda B S hS T) hY) =
      dimension B S hS (pullback (yonedaEquiv.symm p.value) f)
        (isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) f
          (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)) hX hY) := by
  rw [dimension_eq_fiberDimension_of_subsingleton B S hS _ hT (pullback.snd f c) t,
    fiberDimension_pullback_snd B S hS f c hX hY (isAlgebraicSpace_yoneda B S hS T) hf,
    Function.comp_apply, hp]
  exact (fiberDimension_eq_dimension_pullback B S hS f hX hY hf p).1

end AlgebraicGeometry.Space

end
