/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpectralPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules,
docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableImpliesFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CompactRange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.Topology.Spectral.PrespectralOpenSurjection
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# The space of points of a quasi-compact quasi-separated algebraic space is spectral

## Main results

* `AlgebraicGeometry.Space.prespectralSpace_points`: the space of points of an algebraic space is
  prespectral.
* `AlgebraicGeometry.Space.isDecentSpace_of_isAbsolutelyQuasiSeparated`: a quasi-separated algebraic
  space is decent.
* `AlgebraicGeometry.Space.quasiSeparatedSpace_points_of_isAbsolutelyQuasiSeparated`: its space of
  points is quasi-separated.
* `AlgebraicGeometry.Space.spectralSpace_points_of_isQuasiCompactSpace_isAbsolutelyQuasiSeparated`:
  the space of points of a quasi-compact quasi-separated algebraic space is spectral.

## References

* [Stacks Project, Tag 0A4G](https://stacks.math.columbia.edu/tag/0A4G)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 0AHR](https://stacks.math.columbia.edu/tag/0AHR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The space of points of an algebraic space is prespectral. -/
theorem prespectralSpace_points (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) : PrespectralSpace (points B S hS X) := by
  obtain ⟨U, p, hpSurj, hpEt⟩ := hX.exists_atlas
  have hchart : PrespectralSpace (points B S hS (yoneda.obj U)) :=
    (schemePointsHomeomorph B S hS U).isOpenEmbedding.prespectralSpace
  exact prespectralSpace_of_isOpenMap_surjective (continuous_pointsMap B S hS p)
    (isOpenMap_pointsMap_of_isEtale B S hS p (isAlgebraicSpace_yoneda B S hS U) hX
      (isEtale_of_presheaf_etale B S hS hpEt))
    ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX U p).mp hpSurj)

/-- A quasi-separated algebraic space is decent. -/
theorem isDecentSpace_of_isAbsolutelyQuasiSeparated (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X) :
    IsDecentSpace B S hS X :=
  (isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint B S hS X hX).2
    (hasFiniteChartAndRelationFibersAtEveryPoint_of_isReasonableSpace B S hS X
      (isReasonableSpace_of_isVeryReasonableSpace B S hS X hX
        (isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated B S hS X hX
          (isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated B S hS X
            hX hqs))))

/-- A quasi-compact open set of points of an algebraic space is the image of an affine scheme. -/
private theorem exists_isAffine_range_pointsMap_eq (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) {T : Set (points B S hS X)} (hT : IsOpen T)
    (hTc : IsCompact T) :
    ∃ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
        Set.range (pointsMap B S hS (yoneda.obj U) f) = T := by
  let e := openSubspacesOrderIso B S hS X hX
  let O : Subfunctor X := (e.symm ⟨T, hT⟩).1
  have hO : IsOpenSubspace B S hS O := (e.symm ⟨T, hT⟩).2
  have hrange : Set.range (pointsMap B S hS O.toFunctor O.ι) = T := by
    rw [← openSubspacesOrderIso_apply B S hS X hX (e.symm ⟨T, hT⟩)]
    exact congrArg (fun O : Opens _ ↦ O.carrier) (e.apply_symm_apply ⟨T, hT⟩)
  obtain ⟨U, α, hU, hα, -⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS O.toFunctor hO.1).mp
      (isQuasiCompactSpace_of_isCompact_range B S hS hX hO (hrange ▸ hTc))
  refine ⟨U, α ≫ O.ι, hU, ?_⟩
  rw [pointsMap_comp, Set.range_comp, ((presheafSurjective_iff_isSurjective_yoneda B S hS
    O.toFunctor hO.1 U α).mp hα).range_eq, Set.image_univ, hrange]

/-- The image of the points of a fibre product is the intersection of the images. -/
private theorem range_pointsMap_eq_inter {X Y Z P Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : Q ≅ P)
    {p : P ⟶ Y} {q : P ⟶ Z} {f : Y ⟶ X} {g : Z ⟶ X} (h : IsPullback p q f g) :
    Set.range (pointsMap B S hS Q (e.hom ≫ p ≫ f)) =
      Set.range (pointsMap B S hS Y f) ∩ Set.range (pointsMap B S hS Z g) := by
  have he : Function.Surjective (pointsMap B S hS Q e.hom) :=
    fun z ↦ ⟨pointsMap B S hS P e.inv z, by
      rw [← pointsMap_comp_apply, e.inv_hom_id, pointsMap_id, id_eq]⟩
  rw [pointsMap_comp, Set.range_comp, he.range_eq, Set.image_univ]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    refine ⟨⟨_, (pointsMap_comp_apply B S hS p f w).symm⟩, ⟨pointsMap B S hS P q w, ?_⟩⟩
    rw [h.w, pointsMap_comp_apply]
  · rintro _ ⟨⟨a, rfl⟩, ⟨d, hd⟩⟩
    obtain ⟨z, hz, -⟩ := exists_points_of_isPullback B S hS h a d hd.symm
    exact ⟨z, by rw [pointsMap_comp_apply, hz]⟩

/-- The space of points of a quasi-separated algebraic space is quasi-separated. -/
theorem quasiSeparatedSpace_points_of_isAbsolutelyQuasiSeparated
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X) :
    QuasiSeparatedSpace (points B S hS X) := by
  refine ⟨fun A D hA hAc hD hDc ↦ ?_⟩
  obtain ⟨U, f, hU, rfl⟩ := exists_isAffine_range_pointsMap_eq B S hS X hX hA hAc
  obtain ⟨V, g, hV, rfl⟩ := exists_isAffine_range_pointsMap_eq B S hS X hX hD hDc
  obtain ⟨W, hW, ⟨e⟩⟩ := (isAbsolutelyQuasiSeparated_iff_compactSpace_pullback_affine B S hS
    X hX).mp hqs U V f g hU hV
  have : CompactSpace (points B S hS (yoneda.obj W)) :=
    (schemePointsHomeomorph B S hS W).symm.compactSpace
  rw [← range_pointsMap_eq_inter B S hS e (IsPullback.of_hasPullback f g)]
  exact isCompact_range (continuous_pointsMap B S hS _)

/-- The space of points of a quasi-compact quasi-separated algebraic space is spectral. -/
@[stacks 0A4G]
theorem spectralSpace_points_of_isQuasiCompactSpace_isAbsolutelyQuasiSeparated
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hqc : IsQuasiCompactSpace B S hS X)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X) :
    SpectralSpace (points B S hS X) :=
  have hdec : IsDecentSpace B S hS X :=
    isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X hX hqs
  have : CompactSpace (points B S hS X) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS X hX).mp hqc
  have : T0Space (points B S hS X) := t0Space_points_of_isDecentSpace B S hS hX hdec
  have : QuasiSober (points B S hS X) := quasiSober_points_of_isDecentSpace B S hS hX hdec
  have : QuasiSeparatedSpace (points B S hS X) :=
    quasiSeparatedSpace_points_of_isAbsolutelyQuasiSeparated B S hS X hX hqs
  have : PrespectralSpace (points B S hS X) := prespectralSpace_points B S hS X hX
  SpectralSpace.mk

end AlgebraicGeometry.Space
