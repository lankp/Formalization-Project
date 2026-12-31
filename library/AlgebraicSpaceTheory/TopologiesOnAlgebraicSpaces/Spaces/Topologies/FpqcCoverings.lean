/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/FpqcCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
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
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine

/-!
# Refinements of fpqc coverings of algebraic spaces by schemes

An fpqc covering by algebraic spaces is refined by one by schemes.

## Main results

* `AlgebraicGeometry.Space.exists_fpqc_scheme_refinement`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0419
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0419.** An fpqc covering of an algebraic space by algebraic spaces has a refinement by
schemes that is an fpqc covering, where each new member maps to the old one by an étale morphism. -/
@[stacks 0419]
theorem exists_fpqc_scheme_refinement
    {I : Type v} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Xᵢ : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hXᵢ : ∀ i, IsAlgebraicSpace B S hS (Xᵢ i))
    (f : ∀ i, Xᵢ i ⟶ X) (hf : IsFpqcCovering B S hS f) :
    ∃ (T : I → BigFppfOver B S hS) (e : ∀ i, yoneda.obj (T i) ⟶ Xᵢ i),
      (∀ i, (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf (e i)) ∧
        IsFpqcCovering B S hS (fun i ↦ e i ≫ f i) := by
  choose T e hsurj hetale using fun i ↦ (hXᵢ i).exists_atlas
  have hEtaleCovering (i : I) :
      IsEtaleCovering B S hS (fun _ : Unit ↦ yoneda.obj (T i)) (fun _ ↦ e i) := by
    refine ⟨hXᵢ i, fun _ ↦ isAlgebraicSpace_yoneda B S hS (T i),
      fun _ ↦ (isEtale_iff_presheaf_of_yoneda B S hS (e i)).2 (hetale i), ?_⟩
    exact (isJointlySurjective_const_iff B S hS (e i)).2
      ((presheafSurjective_iff_isSurjective_yoneda B S hS (Xᵢ i) (hXᵢ i) (T i) (e i)).1 (hsurj i))
  refine ⟨T, e, hetale, ?_⟩
  exact IsFpqcCovering.reindex B S hS
    (isFpqcCovering_comp B S hS (X := X) (Xi := Xᵢ)
      (Xij := fun ij : Σ _ : I, Unit ↦ yoneda.obj (T ij.1)) hX hXᵢ
      (fun i _ ↦ isAlgebraicSpace_yoneda B S hS (T i)) f (fun i _ ↦ e i) hf
      (fun i ↦ isFpqcCovering_of_isEtaleCovering B S hS
        (fun _ : Unit ↦ yoneda.obj (T i)) (fun _ ↦ e i) (hEtaleCovering i)))
    (σ := fun i : I ↦ (⟨i, ()⟩ : Σ _ : I, Unit))
    (fun p ↦ ⟨p.1, rfl⟩)

end AlgebraicGeometry.Space

end
