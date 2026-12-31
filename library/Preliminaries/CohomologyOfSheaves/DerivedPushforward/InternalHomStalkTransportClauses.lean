/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomStalkTransportClauses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.AlgebraicTopology.DoldKan.PInfty
public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.PUnit
public import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.FlatDegreewise
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomEquivalenceTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitKFlat
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOnSites.Sheaves.Cohomology.DerivedPushforward.InternalHomPullbackDinaturality
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOnSpaces.Functors.Pullback.SectionsAndStalks
public import Preliminaries.SimplicialMethods.SimplicialObject.CechConerve
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.Divisors.AssociatedPoints

/-!
# The tensor-hom bijection of the derived category is natural in the target

Let `(Z, O_Z)` be a ringed space. The bijection of morphisms `A ⟶ RSheafHom(B, C)` and `A ⊗^L B ⟶ C`
in `D(O_Z)` is natural in `C`.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.curriedTargetNatural_ringedSpace`: the statement.

## References

* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedInternalHomPullback

open DCAG.Cohomology.DerivedInternalHomPullback.EquivalenceTranspose

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

attribute [local instance_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

variable (Z : RingedSpace.{u, u})

/-- The bijection `Hom(A, RSheafHom(B, C)) ≃ Hom(A ⊗^L B, C)` on a ringed space. It is reducible
since it only abbreviates `derivedCurryHomEquiv`. -/
abbrev tensorHomBijection
    (A B C : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)) :
    (A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) ≃
      ((internalHomTensorUncurried Z).obj (A, B) ⟶ C) :=
  (RingedSite.derivedCurryHomEquiv (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv

/-- Let `m : C ⟶ C'` be a morphism of `D(O_Z)`. Under the bijection of morphisms
`A ⟶ RSheafHom(B, C)` and `A ⊗^L B ⟶ C`, the composition with `RSheafHom(B, m)` corresponds to the
composition with `m`. -/
theorem derivedCurryHomEquiv_naturality_target_ringedSpace
    (A B : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
    {C C' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (φ : C ⟶ C')
    (ψ : A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) :
    RingedSite.derivedCurryHomEquiv (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C'
        (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).map φ) =
      RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C ψ ≫ φ := by
  convert RingedSite.derivedCurryHomEquiv_naturality_target
    (DCAG.SheafOfModules.ringedSite Z.sheaf) φ ψ using 1

/-- The statement of `derivedCurryHomEquiv_naturality_target_ringedSpace` for the underlying
bijection. -/
theorem derivedCurryHomEquiv_naturality_target_ringedSpace_toEquiv
    (A B : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
    {C C' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (φ : C ⟶ C')
    (ψ : A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) :
    (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C').toEquiv
        (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).map φ) =
      (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv ψ ≫ φ :=
  (congrFun (AddEquiv.coe_toEquiv (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C'))
      (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).map φ)).trans
    ((derivedCurryHomEquiv_naturality_target_ringedSpace Z A B φ ψ).trans
      (congrArg (· ≫ φ)
        (congrFun (AddEquiv.coe_toEquiv (RingedSite.derivedCurryHomEquiv
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C)) ψ).symm))

/-- On a ringed space, the bijection of morphisms `A ⟶ RSheafHom(B, C)` and `A ⊗^L B ⟶ C` is natural
in `C`. -/
theorem curriedTargetNatural_ringedSpace :
    CurriedTargetNatural (DCAG.SheafOfModules.derivedSheafHom Z.sheaf)
      (internalHomTensorUncurried Z) (tensorHomBijection Z) := by
  intro A B C C' φ ψ
  convert derivedCurryHomEquiv_naturality_target_ringedSpace_toEquiv Z A B φ ψ using 1

end DCAG.Cohomology.DerivedInternalHomPullback

end
