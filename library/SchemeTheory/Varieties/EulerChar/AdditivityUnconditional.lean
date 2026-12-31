/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/AdditivityUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Additivity of the Euler characteristic on a proper scheme over a field

For a short exact sequence `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of coherent modules on a scheme `X` proper over a
field, `χ(X, ℱ₂) = χ(X, ℱ₁) + χ(X, ℱ₃)`.

## Main results

* `AlgebraicGeometry.eulerCharacteristic_add_of_shortExact`: the additivity of the Euler
  characteristic.

## References

* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- **Additivity of the Euler characteristic.** For a short exact sequence `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of
coherent modules on a scheme `X` proper over a field, `χ(X, ℱ₂) = χ(X, ℱ₁) + χ(X, ℱ₃)`. -/
@[stacks 08AA, ega "III 2.5.2" "special case"]
theorem eulerCharacteristic_add_of_shortExact (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent] :
    eulerCharacteristic k f S.X₂ =
      eulerCharacteristic k f S.X₁ + eulerCharacteristic k f S.X₃ :=
  have : S.X₁.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent S.X₁
  have : S.X₃.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent S.X₃
  eulerCharacteristic_add_of_shortExact_of_outer k f hS
    (minimalAffineCoverCardinality (⊤ : X.Opens))
    (fun n _ ↦ finiteDimensional_cohomologyOverField_of_isProper k f S.X₁ n)
    (fun n _ ↦ finiteDimensional_cohomologyOverField_of_isProper k f S.X₃ n)
    (fun n hn ↦ isZero_cohomologyOverField_of_affineCoverNum_le k f S.X₁ n hn)
    fun n hn ↦ isZero_cohomologyOverField_of_affineCoverNum_le k f S.X₃ n hn

end AlgebraicGeometry

end
