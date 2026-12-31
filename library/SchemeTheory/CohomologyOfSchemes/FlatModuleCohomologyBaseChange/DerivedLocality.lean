/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatModuleCohomologyBaseChange/DerivedLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.OpenImmersionPullback
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.EnoughInjectives
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition

/-!
# Exact functors and isomorphisms in the derived category

Let `E` be an exact functor between abelian categories and `φ` a morphism of bounded below complexes
whose image under the derived functor of `E` is an isomorphism.  Then `E(Hⁿ(φ))` is an isomorphism
for all `n`.

## Main results

* `isIso_map_homologyFunctor_map`: this statement.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

namespace DCAG.AlgebraicGeometry.ModuleBaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Locality of invertibility -/

/-- If the derived functor of an exact functor `E` takes `φ` to an isomorphism, then `E(Hⁿ(φ))` is
an isomorphism for all `n`. -/
theorem isIso_map_homologyFunctor_map {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (E : C ⥤ D)
    [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {A B : DerivedCategory.Plus C} (φ : A ⟶ B)
    (h : IsIso (E.rightDerivedFunctorPlus.map φ)) (n : ℤ) :
    IsIso (E.map ((DerivedCategory.Plus.homologyFunctor C n).map φ)) := by
  exact (NatIso.isIso_map_iff (DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso E n) φ).1
    (Functor.map_isIso (DerivedCategory.Plus.homologyFunctor D n) _)

end DCAG.AlgebraicGeometry.ModuleBaseChange
