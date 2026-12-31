/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/JacobsonFiniteTypePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AlgebraicGeometry.Spaces.Decent.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverField
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Jacobson
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.LocalProperties.Jacobson
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.JacobsonPuncturedSpectrum.Basic

/-!
# Finite type points of a decent Jacobson algebraic space

The points of finite type of a decent Jacobson algebraic space `X` are the closed points of `|X|`.

## Main results

* `AlgebraicGeometry.Space.isClosed_singleton_of_isFiniteTypePoint_pointsMap`: in an étale chart by
  a Jacobson scheme, the points over a point of finite type are closed.
* `AlgebraicGeometry.Space.isClosed_singleton_of_isClosed_singleton_pointsMap`: in an étale chart of
  a decent algebraic space, the points over a closed point are closed.
* `AlgebraicGeometry.Space.finiteTypePoints_eq_setOf_isClosed_singleton`: the points of finite type
  of a decent Jacobson algebraic space are its closed points (Stacks 0BA5).

## References

* [Stacks Project, Tag 03K2](https://stacks.math.columbia.edu/tag/03K2)
* [Stacks Project, Tag 03K5](https://stacks.math.columbia.edu/tag/03K5)
* [Stacks Project, Tag 06EF](https://stacks.math.columbia.edu/tag/06EF)
* [Stacks Project, Tag 0BA5](https://stacks.math.columbia.edu/tag/0BA5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An étale scheme over the spectrum of a field is discrete. -/
private theorem discreteTopology_of_etale {X Y : Scheme.{u}} [Subsingleton Y] (f : X ⟶ Y)
    [Etale f] : DiscreteTopology X :=
  have h := locallyQuasiFinite_of_etale f
  have := h.1
  (locallyQuasiFinite_iff_discreteTopology_of_subsingleton f).1 h.2

/-- Let `φ : U ⟶ X` be an étale morphism from a Jacobson scheme to an algebraic space.  The points
of `U` over a point of finite type of `X` are closed. -/
theorem isClosed_singleton_of_isFiniteTypePoint_pointsMap
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X}
    (hφetale : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hUJac : JacobsonSpace ((BigFppfOver.toScheme B S hS).obj U))
    {x : points B S hS X} (hx : IsFiniteTypePoint B S hS X x)
    (u : points B S hS (yoneda.obj U))
    (hu : pointsMap B S hS (yoneda.obj U) φ u = x) :
    IsClosed ({u} : Set (points B S hS (yoneda.obj U))) := by
  obtain ⟨p, hpx, hplft⟩ := hx
  let A := p.siteObject B S hS X
  let η : yoneda.obj A ⟶ X := yonedaEquiv.symm p.value
  have hη := Functor.relativelyRepresentable.of_diag hX.diagonal_representable η
  let r := yoneda.preimage (hη.fst φ)
  have h : IsPullback (yoneda.map r) (yoneda.map (hη.snd φ)) η φ := by
    simpa [r] using hη.isPullback φ
  have : Etale ((BigFppfOver.toScheme B S hS).map r) := hφetale.property η _ r h.flip
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (hη.snd φ)) :=
    hplft _ U _ φ _ ((presheaf_yoneda_map_etale_iff B S hS r).2 this) hφetale h.w.symm
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj A) :=
    inferInstanceAs (Subsingleton (Spec (.of p.carrier)))
  have := discreteTopology_of_etale ((BigFppfOver.toScheme B S hS).map r)
  obtain ⟨z, -⟩ := surjective_pointsToScheme B S hS A (IsLocalRing.closedPoint p.carrier)
  obtain ⟨w, -, rfl⟩ := exists_points_of_isPullback B S hS h z u
    ((FieldValuedPoint.pointsMap_eq_class B S hS p z).trans (hpx.trans hu.symm))
  rw [isClosed_singleton_iff_isClosed_singleton_pointsToScheme, pointsToScheme_pointsMap_yoneda]
  exact ((BigFppfOver.toScheme B S hS).map (hη.snd φ)).closedPoints_subset_preimage_closedPoints
    (isClosed_discrete _)

/-- Let `φ : U ⟶ X` be an étale morphism from a scheme to a decent algebraic space.  The points of
`U` over a closed point of `X` are closed. -/
theorem isClosed_singleton_of_isClosed_singleton_pointsMap
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) {u : points B S hS (yoneda.obj U)}
    (hu : IsClosed ({pointsMap B S hS (yoneda.obj U) φ u} : Set (points B S hS X))) :
    IsClosed ({u} : Set (points B S hS (yoneda.obj U))) := by
  refine isClosed_of_closure_subset fun v hv ↦ ?_
  have huv : u ⤳ v := specializes_iff_mem_closure.2 hv
  exact eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers B S hS hX
    (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec) U φ hφ v u
    ((huv.map (continuous_pointsMap B S hS φ)).mem_closed hu rfl) huv

/-- **Stacks 0BA5**, at a point.  A point of a decent Jacobson algebraic space `X` is of finite type
if and only if it is a closed point of `|X|`. -/
@[stacks 0BA5 "pointwise form"]
theorem isFiniteTypePoint_iff_isClosed_singleton
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X)
    (hJac : ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a ∧
      JacobsonSpace ((BigFppfOver.toScheme B S hS).obj U))
    (x : points B S hS X) :
    IsFiniteTypePoint B S hS X x ↔ IsClosed ({x} : Set (points B S hS X)) := by
  obtain ⟨U, φ, hφsurj, hφ, hU⟩ := hJac
  have hsurj := (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U φ).1 hφsurj
  refine ⟨fun hx ↦ isClosed_of_closure_subset fun y hy ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hsurj y
    obtain ⟨u, huw, rfl⟩ := exists_specializes_pointsMap_eq_of_isEtale B S hS
      (specializes_iff_mem_closure.2 hy)
      (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec x) U φ hφ w rfl
    rw [huw.mem_closed
      (isClosed_singleton_of_isFiniteTypePoint_pointsMap B S hS hX hφ hU hx u rfl) rfl]
    rfl
  · obtain ⟨u, rfl⟩ := hsurj x
    refine (isFiniteTypePoint_iff_exists_isClosed_etaleChart B S hS X hX _).2
      ⟨U, φ, schemePointRepresentative B S hS U (pointsToScheme B S hS U u),
        (isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφ, ?_, ?_⟩
    · rw [schemePointRepresentative_point,
        ← isClosed_singleton_iff_isClosed_singleton_pointsToScheme]
      exact isClosed_singleton_of_isClosed_singleton_pointsMap B S hS hX hdec hφ hx
    · rw [class_schemePointRepresentative_pointsToScheme]

/-- **Stacks 0BA5**.  The points of finite type of a decent Jacobson algebraic space `X` are the
closed points of `|X|`. -/
@[stacks 0BA5]
theorem finiteTypePoints_eq_setOf_isClosed_singleton
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X)
    (hJac : ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a ∧
      JacobsonSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    finiteTypePoints B S hS X = {x | IsClosed ({x} : Set (points B S hS X))} :=
  Set.ext fun x ↦ isFiniteTypePoint_iff_isClosed_singleton B S hS hX hdec hJac x

end AlgebraicGeometry.Space

end
