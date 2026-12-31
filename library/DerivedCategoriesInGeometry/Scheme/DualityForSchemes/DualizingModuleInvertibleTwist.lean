/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleInvertibleTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexHomInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Preliminaries.Categories.Adjunction.UnitRetract
public import Preliminaries.Categories.Limits.CoproductOffDiagonal
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSingleTensorIso
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorShiftCancel
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.ClauseOneToTwo
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.ClauseThree
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Connected
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.FactorInvertible
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.FactorUnit
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.GlobalPairing
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.GlobalSplitting
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalHomotopy
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalPairing
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalStalk
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualIsPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.CommutativeAlgebra.LocalRing.IdempotentElem
public import Preliminaries.DerivedCategories.DerivedCategory.MapsInverseUpToHomotopy
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorLimit
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
public import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.AssociatedSheaf.FreeRetract
public import Preliminaries.SheavesOfModules.AssociatedSheaf.TensorNaturality
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import Preliminaries.SheavesOfModules.MeromorphicGenericPointDecomposition.Coproduct
public import Preliminaries.SheavesOfModules.StalkRestrictOpen
public import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.ConstructionsOfSchemes.MeromorphicGenericPointDecomposition.Quasicoherent
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.TwistDegreeOne

/-!
# A dualizing module is unique up to a twist by an invertible module

Let `X` be a locally Noetherian scheme. The dualizing module of a dualizing complex is determined by
the complex, and two dualizing modules on a connected `X` differ by an invertible module
([Stacks, Tag 0AWH]).

## Main results

* `DCAG.Duality.IsDualizingModuleOf.shift`: the dualizing module of `K` is that of `K⟦k⟧`.
* `DCAG.Duality.IsDualizingModuleOf.unique`: a dualizing complex has at most one dualizing module.
* `DCAG.Duality.IsDualizingModuleOf.exists_isInvertibleModule_iso_sheafTensor`: for `X` connected
  and dualizing modules `ω`, `ω'` there is an invertible module `ℒ` with `ω' ≅ ω ⊗ ℒ`.
* `DCAG.Duality.isDualizingComplex_Q_of_isDualizingComplex_Q`: whether a complex is dualizing does
  not depend on the model of the derived category.

## References

* [Stacks Project, Tag 0AWH](https://stacks.math.columbia.edu/tag/0AWH)
* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u w w'

namespace DCAG.Duality

section Model

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The image of `Q E` under restriction to an open `U`, in any model of the derived category,
is the image of the restricted complex. -/
private def restrictMapDerivedCategoryQIso.{v} (h : HasDerivedCategory.{v} X.Modules)
    (U : X.Opens) [HasDerivedCategory U.toScheme.Modules] (E : CochainComplex X.Modules ℤ) :
    (@Functor.mapDerivedCategory _ _ _ h _ _ _ _ (Scheme.Modules.restrictFunctor U.ι)
        _ _ _).obj ((@DerivedCategory.Q _ _ _ h).obj E) ≅
      DerivedCategory.Q.obj (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E) :=
  let := h
  (Functor.mapDerivedCategoryFactors (Scheme.Modules.restrictFunctor U.ι)).app E

/-- Being a dualizing complex does not depend on the model of `D(𝒪_X)`. If a complex `E`
of `𝒪_X`-modules is a dualizing complex in one model of the derived category, it is one in any
other: the restriction to an affine open of its image is, in both models, the image of the
restricted complex. -/
theorem isDualizingComplex_Q_of_isDualizingComplex_Q (h₁ : HasDerivedCategory.{w} X.Modules)
    (h₂ : HasDerivedCategory.{w'} X.Modules) (E : CochainComplex X.Modules ℤ)
    (hE : @IsDualizingComplex X _ h₁ ((@DerivedCategory.Q _ _ _ h₁).obj E)) :
    @IsDualizingComplex X _ h₂ ((@DerivedCategory.Q _ _ _ h₂).obj E) := by
  intro U hU
  obtain ⟨ω, hω, ⟨e⟩⟩ := hE U hU
  let := HasDerivedCategory.standard U.toScheme.Modules
  refine ⟨ω, hω, ⟨?_ ≪≫ e⟩⟩
  exact restrictMapDerivedCategoryQIso h₂ U E ≪≫ (restrictMapDerivedCategoryQIso h₁ U E).symm

end Model

section Uniqueness

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- A shift of a dualizing complex on a locally Noetherian scheme is a dualizing complex, for any
model of the derived category. `DCAG.Duality.isDualizingComplex_shift` is the same statement at
`HasDerivedCategory.standard`. -/
theorem IsDualizingComplex.shift [HasDerivedCategory.{w} X.Modules]
    {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K) (k : ℤ) :
    IsDualizingComplex (K⟦k⟧) := by
  intro U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, ⟨e⟩⟩ := hK U hU
  exact ⟨ω⟦k⟧, Dualizing.isDualizingComplex_shift ω hω k,
    ⟨((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.commShiftIso k).app K ≪≫
      (shiftFunctor _ k).mapIso e ≪≫
      (((tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom)
        |>.mapDerivedCategory.commShiftIso k).app ω).symm⟩⟩

end Uniqueness

end DCAG.Duality
