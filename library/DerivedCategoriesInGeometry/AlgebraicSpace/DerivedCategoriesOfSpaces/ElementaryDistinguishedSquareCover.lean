/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ElementaryDistinguishedSquareCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductPullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquareSndLifts
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartPointLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModuleShriekSupport
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import Preliminaries.Topology.Noetherian.Image
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.Schemes.ClopenIdempotent

/-!
# The two members of an elementary distinguished square cover the space

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of algebraic spaces.  Then `|X|` is
the union of `|U|` and the image of `|V|`, and an object of `D(𝒪_X)` is perfect if its restrictions
to `U` and `V` are.

## Main results

* `AlgebraicGeometry.Space.mem_range_edsOpenHom_or_mem_range_edsEtaleHom`
* `AlgebraicGeometry.Space.isPerfect_of_isPerfect_edsRestrict`

## References

* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)


section Square

variable {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- Each point of `X` lies in the image of `|U|` or of `|V|`. -/
theorem mem_range_edsOpenHom_or_mem_range_edsEtaleHom (x : points B S hS W.1) :
    x ∈ Set.range (pointsMap B S hS (edsOpen B S hS hsq).1 (edsOpenHom B S hS hsq).hom) ∨
      x ∈ Set.range (pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom) := by
  by_cases hx : x ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)
  · exact Or.inl hx
  · right
    obtain ⟨xb, rfl⟩ := exists_geometricRepresentative B S hS W.1 x
    let t : GeometricPointLift B S hS (edsEtaleHom B S hS hsq).hom xb :=
      (uniqueGeometricPointLiftEdsEtaleHom B S hS hsq xb hx).default
    refine ⟨(liftGeometricPoint B S hS (edsEtaleHom B S hS hsq) t).image, ?_⟩
    rw [← geometricPointMap_image, geometricPointMap_liftGeometricPoint]

/-- The étale charts of `X` that come from charts of the members `U` (`true`) and `V` (`false`) of
an elementary distinguished square. -/
abbrev edsChart (b : Bool) : SmallEtale B S hS W.1 :=
  match b with
  | true => (smallEtalePostcomp B S hS (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)).obj
      (exists_surjective_smallEtale_chart B S hS (edsOpen B S hS hsq).1
        (edsOpen B S hS hsq).2).choose
  | false => (smallEtalePostcomp B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).obj
      (exists_surjective_smallEtale_chart B S hS (edsEtale B S hS hsq).1
        (edsEtale B S hS hsq).2).choose

/-- The charts `edsChart` cover the final object of the small étale site of `X`. -/
theorem coversTop_edsChart :
    (SmallEtale.topology B S hS W.1).CoversTop (edsChart B S hS hsq) := by
  refine SmallEtale.coversTop_of_forall_mem_range B S hS fun x ↦ ?_
  rcases mem_range_edsOpenHom_or_mem_range_edsEtaleHom B S hS hsq x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨z, rfl⟩ := (exists_surjective_smallEtale_chart B S hS (edsOpen B S hS hsq).1
      (edsOpen B S hS hsq).2).choose_spec y
    exact ⟨true, z, congrFun (pointsMap_comp B S hS _ _ (edsOpenHom B S hS hsq).hom) z⟩
  · obtain ⟨z, rfl⟩ := (exists_surjective_smallEtale_chart B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2).choose_spec y
    exact ⟨false, z, congrFun (pointsMap_comp B S hS _ _ (edsEtaleHom B S hS hsq).hom) z⟩

/-- The members of an elementary distinguished square: the open subspace at `true`, the étale space
at `false`. -/
abbrev edsCoverMember : Bool → AlgebraicSpaces B S hS
  | true => edsOpen B S hS hsq
  | false => edsEtale B S hS hsq

/-- The morphisms from the members of an elementary distinguished square to the space. -/
abbrev edsCoverMemberHom : (b : Bool) → edsCoverMember B S hS hsq b ⟶ W
  | true => edsOpenHom B S hS hsq
  | false => edsEtaleHom B S hS hsq

/-- The morphisms from the members of an elementary distinguished square to the space are étale. -/
theorem isEtale_edsCoverMemberHom : (b : Bool) → IsEtale B S hS (edsCoverMemberHom B S hS hsq b).hom
  | true => isEtale_edsOpenHom B S hS hsq
  | false => isEtale_edsEtaleHom B S hS hsq

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify smallEtaleRingedSite_wEqualsLocallyBijective

/-- An object of `D(𝒪_X)` whose restrictions to `U` and to `V` are perfect is perfect. -/
theorem isPerfect_of_isPerfect_edsRestrict (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hU : (smallEtaleRingedSite B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2).IsPerfect
      ((etaleModulePullback B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E))
    (hV : (smallEtaleRingedSite B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2).IsPerfect
      ((etaleModulePullback B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj E)) :
    (smallEtaleRingedSite B S hS W.1 W.2).IsPerfect E := by
  refine isPerfect_of_forall_isPerfect_etaleModulePullback B S hS (edsCoverMember B S hS hsq)
    (edsCoverMemberHom B S hS hsq) (isEtale_edsCoverMemberHom B S hS hsq) ?_ E ?_
  · intro U
    refine (SmallEtale.topology B S hS W.1).superset_covering ?_ (coversTop_edsChart B S hS hsq U)
    rintro Z g ⟨_ | _, ⟨k⟩⟩
    · exact ⟨⟨false, _⟩, ⟨k⟩⟩
    · exact ⟨⟨true, _⟩, ⟨k⟩⟩
  · rintro (_ | _)
    exacts [hV, hU]

end Square

end AlgebraicGeometry.Space
