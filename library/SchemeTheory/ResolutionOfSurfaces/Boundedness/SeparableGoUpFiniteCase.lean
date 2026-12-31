/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpFiniteCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.ResolutionOfSurfaces.Boundedness.SeparableGoUpTrace
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated

/-!
# The function field of a birational morphism to an affine scheme

## Main results

* `AlgebraicGeometry.SeparableGoUp.isFractionRing_functionField_of_isBirational`: if an integral
  scheme is birational over `Spec R`, its function field is a fraction field of `R`.

## References

* [Stacks Project, Tag 0AXL](https://stacks.math.columbia.edu/tag/0AXL)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.SeparableGoUp

/-- If an integral scheme is birational over `Spec R`, its function field is a fraction field of
`R`. -/
theorem isFractionRing_functionField_of_isBirational {R : CommRingCat.{u}} [IsDomain R]
    {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec R) (hf : IsBirational f) :
    letI : Algebra R X.functionField := ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom).toAlgebra
    IsFractionRing R X.functionField := by
  let : Algebra R X.functionField := ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom).toAlgebra
  have : IsDominant f := hf.isDominant
  have hψ : ∀ r : R, dominantFunctionFieldMap f (algebraMap R (Spec R).functionField r) =
      algebraMap R X.functionField r := fun r ↦ by
    rw [RingHom.algebraMap_toAlgebra]
    exact dominantFunctionFieldMap_germ f ⊤ trivial ((Scheme.ΓSpecIso R).inv r)
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R)
    { RingEquiv.ofBijective (dominantFunctionFieldMap f)
        (DCAG.Chow.bijective_dominantFunctionFieldMap_of_isBirational f hf) with
      commutes' := hψ : (Spec R).functionField ≃ₐ[R] X.functionField }

end AlgebraicGeometry.SeparableGoUp
