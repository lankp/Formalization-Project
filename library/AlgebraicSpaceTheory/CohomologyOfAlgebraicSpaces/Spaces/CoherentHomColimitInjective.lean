/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitOverComplement
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleImageFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPartRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.BigSiteColimits.AffineEssentialSurjectivity
public import SchemeTheory.Descent.BigSiteColimits.AffineFamilyDatum
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent

/-!
# Charts over the complement of `V(ℐ)`

Let `ℐ` be a sheaf of ideals on an algebraic space `X` and `U = X ∖ V(ℐ)`.

## Main results

* `exists_pc_eq`: a chart of `X` that maps to a chart of `U` is a chart of `U`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe w v₁ u₁ u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)

/-- A chart of `X` whose morphism to `X` factors through `U = X ∖ V(ℐ)` is a chart of `U`. -/
private theorem exists_pc_eq_of_factor {W : SmallEtale B S hS X.1}
    (k : yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W) ⟶
      (idealComplementSubfunctor B S hS X I).toFunctor)
    (hk : k ≫ (idealComplementSubfunctor B S hS X I).ι = W.1.hom) :
    ∃ V' : SmallEtale B S hS (idealComplement B S hS X I).1, pc B S hS X I V' = W := by
  have hEtaleRespectsIso : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @AlgebraicGeometry.Etale.{u})
  have hRespectsIso : MorphismProperty.RespectsIso
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.RespectsIso.inverseImage _ (BigFppfOver.toScheme B S hS)
  have hk2 : k ≫ (idealComplementι B S hS X I).hom = W.1.hom := hk
  have hk' : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf k := by
    refine MorphismProperty.relative_of_comp_mono yoneda _ k
      (idealComplementSubfunctor B S hS X I).ι ?_
    rw [hk]
    exact W.2
  refine ⟨⟨CostructuredArrow.mk k, hk'⟩, ?_⟩
  refine ObjectProperty.FullSubcategory.ext ?_
  change CostructuredArrow.mk (k ≫ (idealComplementι B S hS X I).hom) = W.obj
  rw [hk2]
  exact (CostructuredArrow.eq_mk W.obj).symm

/-! ### Charts of `X` lying over a chart of `U` -/

/-- A chart of `X` with a morphism to a chart of `U = X ∖ V(ℐ)` is a chart of `U`. -/
theorem exists_pc_eq {V : SmallEtale B S hS (idealComplement B S hS X I).1}
    {W : SmallEtale B S hS X.1} (g : W ⟶ pc B S hS X I V) :
    ∃ V' : SmallEtale B S hS (idealComplement B S hS X I).1, pc B S hS X I V' = W :=
  exists_pc_eq_of_factor B S hS X I (yoneda.map g.hom.left ≫ V.1.hom)
    ((Category.assoc _ _ _).trans (CostructuredArrow.w g.hom))

end AlgebraicGeometry.Space

end
