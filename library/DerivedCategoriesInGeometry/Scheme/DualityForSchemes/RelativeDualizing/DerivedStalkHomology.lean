/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DerivedStalkHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction

/-!
# Stalks of the cohomology sheaves of a complex

The stalk at `x` of the cohomology sheaf `H^i(K)` is the cohomology in degree `i` of the stalk of
`K` at `x`.

## Main definitions

* `DCAG.Duality.stalkHomologyIso`: the isomorphism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u w

namespace DCAG.Duality

section StalkHomology

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- The stalk at `x` of `H^i(K)` is the cohomology in degree `i` of the stalk at `x` of a complex
`E` that represents `K`. -/
def stalkHomologyIso (x : X) {K : DerivedCategory X.Modules} (E : CochainComplex X.Modules ℤ)
    (e : DerivedCategory.Q.obj E ≅ K) (i : ℤ) :
    (modulesStalkFunctor x).obj ((DerivedCategory.homologyFunctor X.Modules i).obj K) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) i).obj
        (derivedStalkOfComplex x E) :=
  (modulesStalkFunctor x).mapIso
      ((DerivedCategory.homologyFunctor X.Modules i).mapIso e.symm ≪≫
        (DerivedCategory.homologyFunctorFactors X.Modules i).app E) ≪≫
    ((E.sc i).mapHomologyIso (modulesStalkFunctor x)).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (X.presheaf.stalk x)) i).app
      (((schemeStalkModuleFunctor x).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)).symm

end StalkHomology

end DCAG.Duality
