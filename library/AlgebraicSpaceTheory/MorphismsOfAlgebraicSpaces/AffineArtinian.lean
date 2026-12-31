/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/AffineArtinian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Morphisms from the spectrum of an Artinian ring

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isArtinianRing`: a morphism from the spectrum of an
  Artinian ring to a quasi-separated algebraic space is affine.

## References

* [Stacks Project, Tag 09TF](https://stacks.math.columbia.edu/tag/09TF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A quasi-compact scheme étale over the spectrum of an Artinian ring is affine. -/
private theorem isAffine_of_etale_of_isArtinianRing {A : CommRingCat.{u}} [IsArtinianRing A]
    {X : Scheme.{u}} [CompactSpace X] (f : X ⟶ Spec A) [Etale f] : IsAffine X := by
  have : LocallyQuasiFinite f := by
    rw [locallyQuasiFinite_iff]
    intro U hU V hV hVpre
    have hφ : (f.appLE U V hVpre).hom.Etale := f.etale_appLE hU hV hVpre
    algebraize [(f.appLE U V hVpre).hom]
    exact Algebra.IsUnramifiedAt.instQuasiFiniteOfEssFiniteTypeOfFormallyUnramified
  have : DiscreteTopology X := isDiscrete_univ_iff.mp <| by
    simpa using
      f.isDiscrete_preimage (isDiscrete_univ_iff.mpr (inferInstance : DiscreteTopology (Spec A)))
  have : Finite X := finite_of_compact_of_discrete
  infer_instance

/-- A morphism from the spectrum of an Artinian ring to a quasi-separated algebraic space `F` is
affine: its fibre product with an affine scheme étale over `F` is quasi-compact and étale over
an Artinian ring, so it is affine.  The spectrum is an object of the big fppf site. -/
@[stacks 09TF]
theorem isAffineHom_of_isArtinianRing (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (A : CommRingCat.{u}) [IsArtinianRing A] (hA : B.Contains (Spec A)) (p : B.obj hA ⟶ B.obj hS)
    (f : yoneda.obj (Over.mk p) ⟶ F) :
    IsAffineHom B S hS f := by
  refine ((isAffineHom_tfae_of_isAlgebraicSpace B S hS f
    (isAlgebraicSpace_yoneda B S hS (Over.mk p)) hF).out 3 2).mp fun V g hg ↦ ?_
  obtain ⟨W, hW, ⟨e⟩⟩ := (isAbsolutelyQuasiSeparated_iff_compactSpace_pullback_affine
    B S hS F hF).mp hqs (Over.mk p) _ f g (inferInstanceAs (IsAffine (Spec A)))
      (BigAffineFppf.isAffine_toScheme_obj B S hS V)
  have sq : IsPullback (yoneda.map (yoneda.preimage (e.hom ≫ pullback.fst f g)))
      (yoneda.map (yoneda.preimage (e.hom ≫ pullback.snd f g))) f g := by
    simpa using IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ e rfl rfl
  have : Etale ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (e.hom ≫ pullback.fst f g))) :=
    (presheaf_etale_of_isEtale B S hS hg).property _ _ _ sq.flip
  exact ⟨⟨W, isAffine_of_etale_of_isArtinianRing (A := A)
    ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (e.hom ≫ pullback.fst f g)))⟩, _, _, sq⟩

end AlgebraicGeometry.Space

end
