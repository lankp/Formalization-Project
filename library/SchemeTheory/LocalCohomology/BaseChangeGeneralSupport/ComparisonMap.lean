/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/BaseChangeGeneralSupport/ComparisonMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.HomologyFunctorLinear
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.LocalCohomology.DepthVanishing.Supported
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection

/-!
# Derived extension of scalars along a flat ring map

Let `f : A →+* B` be a ring map such that `B ⊗_A -` is exact.  The derived functor
`B ⊗ᴸ_A -` is the functor that applies `B ⊗_A -` to each term of a complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u v uB

namespace DCAG.LocalCohomology

variable {A : Type u} {B : Type uB} [CommRing A] [CommRing B]

/-- If `B ⊗_A -` is exact, then `B ⊗ᴸ_A -` is the functor that `B ⊗_A -` induces on derived
categories. -/
def derivedExtensionScalarsIsoMapDerivedCategory (f : A →+* B)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, uB, max u uB v} f)] :
    (derivedExtensionScalarsGeneral.{u, v, uB} f).functor ≅
      (ModuleCat.extendScalars.{u, uB, max u uB v} f).mapDerivedCategory :=
  have := (ModuleCat.extendRestrictScalarsAdj.{max u v, u, uB} f).isLeftAdjoint
  let F := ModuleCat.extendScalars.{u, uB, max u uB v} f
  let D := derivedExtensionScalarsGeneral.{u, v, uB} f
  let W := HomologicalComplex.quasiIso (ModuleCat.{max u uB v} A) (ComplexShape.up ℤ)
  have := Functor.isLeftDerivedFunctor_of_inverts W F.mapDerivedCategory F.mapDerivedCategoryFactors
  Functor.leftDerivedNatIso D.functor F.mapDerivedCategory D.comparison
    F.mapDerivedCategoryFactors.hom W (Iso.refl _)

end DCAG.LocalCohomology
