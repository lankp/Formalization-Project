/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/ClosedImmersionNormalizedStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingBridge
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionTwistedInverseImageLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherentAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.LongExactSequence.Triangulated
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedUniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityCompleteLocal
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapDerivedCategorySquare
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.MoreOnAlgebra.LocalCohomology.TopLocalCohomology
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic

/-!
# Normalized stalks of a dualizing complex

Let `K` be a complex on a locally Noetherian scheme `X` and let `ω` be a dualizing complex over `A
= Γ(X, U)` that gives `K` on the affine open `U`.  The stalk of `K` at a point `x` of `U` is a
normalized dualizing complex if and only if the dimension function of `ω` is zero at the prime of
`x`.

## Main results

* `DCAG.Duality.isDualizingModelOn_standard_iff`: that `ω` gives `K` on `U` does not depend on the
  model of the derived category.
* `DCAG.Duality.isNormalizedDualizingComplex_derivedStalkFunctor_iff`: the equivalence.
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

attribute [local instance 100] HasDerivedCategory.standard in
/-- That a dualizing complex `ω` over `Γ(X, U)` gives `K` on the affine open `U` holds at the
standard model of the derived category if and only if it holds at the locally small one. -/
theorem isDualizingModelOn_standard_iff {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) {U : X.Opens}
    (hU : IsAffineOpen U) (ω : DerivedCategory (ModuleCat.{u} Γ(X, U))) :
    @IsDualizingModelOn X _ (HasDerivedCategory.standard _) K U hU ω ↔
      IsDualizingModelOn ((DCAG.Injectives.grothendieckModelEquiv.{u} X.Modules).functor.obj K)
        hU ω := by
  let := HasDerivedCategory.standard U.toScheme.Modules
  have e := DCAG.Injectives.mapDerivedCategoryObjIso.{u} X.Modules
    (Scheme.Modules.restrictFunctor U.ι) K
  exact and_congr_right fun _ ↦ ⟨fun ⟨i⟩ ↦ ⟨e.symm ≪≫ i⟩, fun ⟨i⟩ ↦ ⟨e ≪≫ i⟩⟩

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- The definition of a normalized dualizing complex does not depend on the universe to which the
residue field is lifted: from `u` to `0`. -/
theorem isNormalizedDualizingComplex_ulift_zero_of_isNormalizedDualizingComplex
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {ω : DerivedCategory (ModuleCat.{u} A)}
    (h : Dualizing.IsNormalizedDualizingComplex.{u, u} ω) :
    Dualizing.IsNormalizedDualizingComplex.{u, 0} ω :=
  ⟨h.1, h.2.map fun e ↦ e.trans
    ((DerivedCategory.singleFunctor (ModuleCat.{u} (IsLocalRing.ResidueField A)) 0).mapIso
      (LinearEquiv.toModuleIso
        (ULift.moduleEquiv.trans ULift.moduleEquiv.symm)))⟩

/-- The derived stalk functor on the class of a complex `E` is the stalk of `E`. -/
def derivedStalkFunctorObjIsoDerivedStalkOfComplex {X : Scheme.{u}} (x : X)
    (E : CochainComplex X.Modules ℤ) :
    (derivedStalkFunctor x).obj (DerivedCategory.Q.obj E) ≅ derivedStalkOfComplex x E :=
  (DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategoryFactors.app E ≪≫
    DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex
        (show DCAG.ModuleSkyscraper.modulesStalkFunctor X x ≅ modulesStalkFunctor x from
          (restrictScalarsStalkFunctorIso x).symm) (ComplexShape.up ℤ)).app E)

/-- Let `ω` be a dualizing complex over `Γ(X, U)` that gives `K` on the affine open `U`.  The stalk
of `K` at `x` in `U` is a normalized dualizing complex over `𝒪_{X,x}` if and only if the dimension
function of `ω` is zero at the prime of `x`. -/
theorem isNormalizedDualizingComplex_derivedStalkFunctor_iff {X : Scheme.{u}}
    [IsLocallyNoetherian X] (K : DerivedCategory X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (ω : DerivedCategory (ModuleCat.{u} Γ(X, U))) (hω : IsDualizingModelOn K hU ω)
    (x : X) (hx : x ∈ U) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    Dualizing.IsNormalizedDualizingComplex.{u, 0} ((derivedStalkFunctor x).obj K) ↔
      Dualizing.dualizingDimension.{u, u} ω (hU.primeIdealOf ⟨x, hx⟩) = 0 := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let E := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj E ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have key := isNormalizedDualizingComplex_derivedStalkOfComplex_shift_iff E ⟨e⟩ hU x hx ω hω 0
  let iso : (derivedStalkFunctor x).obj K ≅ (derivedStalkOfComplex x E)⟦-(0 : ℤ)⟧ :=
    (derivedStalkFunctor x).mapIso e.symm ≪≫ derivedStalkFunctorObjIsoDerivedStalkOfComplex x E ≪≫
      ((shiftFunctorZero' (DerivedCategory (ModuleCat.{u} (X.presheaf.stalk x))) (-(0 : ℤ))
        neg_zero).app _).symm
  exact ⟨fun h ↦ (key.1 ((Dualizing.isNormalizedDualizingComplex_congr.{u, u} iso).1
      (DCAG.LocalCohomology.isNormalizedDualizingComplex_of_ulift_zero h))).symm,
    fun h ↦ isNormalizedDualizingComplex_ulift_zero_of_isNormalizedDualizingComplex
      ((Dualizing.isNormalizedDualizingComplex_congr.{u, u} iso).2 (key.2 h.symm))⟩

end Standard

end DCAG.Duality
