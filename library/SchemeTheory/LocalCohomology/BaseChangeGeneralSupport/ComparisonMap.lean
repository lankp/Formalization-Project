/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/BaseChangeGeneralSupport/ComparisonMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.RingTheory.KrullDimension.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Preliminaries.DerivedCategories.HomologyFunctorLinear
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.IndecomposableInjective
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.DirectSumDecomposition
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.MoreOnAlgebra.LocalCohomology.DepthVanishing.Supported
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.LocalCohomology.ModulesSupportedIn
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.Categories.Subobject.Butterfly
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.LinearAlgebra.Basis.Prod
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Mathlib.Algebra.Module.Torsion.Basic
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction

/-!
# The base-change comparison for local cohomology with general support

Let `f : A →+* B` be a ring map and `T ⊆ Spec A`, with preimage `T' = (Spec f)⁻¹(T)`. This file
builds the degree-zero change-of-rings map `Γ_T(M) ⊗_A B ⟶ Γ_{T'}(M ⊗_A B)`, right derives it
on the degreewise model of extension of scalars when that functor is left exact, and transports
it to `derivedExtensionScalarsGeneral`, giving the canonical comparison
`derivedSectionsWithSupportInBaseChangeMap`, compatible with the augmentations and natural in
the support.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v uB w

namespace DCAG.LocalCohomology

section BaseChange

open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

variable {A : Type u} {B : Type uB} [CommRing A] [CommRing B]

/-- Extension of scalars is a left adjoint. -/
private theorem extendScalars_isLeftAdjoint (f : A →+* B) :
    (ModuleCat.extendScalars.{u, uB, max u uB v} f).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{max u v, u, uB} f).isLeftAdjoint

attribute [local instance] extendScalars_isLeftAdjoint

private theorem extendScalars_additive (f : A →+* B) :
    (ModuleCat.extendScalars.{u, uB, max u uB v} f).Additive :=
  CategoryTheory.rightExactFunctor_le_additiveFunctor _ _ _
    (by change CategoryTheory.Limits.PreservesFiniteColimits _; infer_instance)

attribute [local instance] extendScalars_additive

section Exact

/-- Degreewise extension of scalars along a flat ring map, read on derived categories, is a left
adjoint; its right adjoint is restriction of scalars. -/
theorem mapDerivedCategory_isLeftAdjoint (f : A →+* B)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, uB, max u uB v} f)] :
    (ModuleCat.extendScalars.{u, uB, max u uB v} f).mapDerivedCategory.IsLeftAdjoint :=
  (Adjunction.mapDerivedCategory
    (ModuleCat.extendRestrictScalarsAdj.{max u v, u, uB} f)).isLeftAdjoint

attribute [local instance] mapDerivedCategory_isLeftAdjoint

/-- For a flat ring map, derived extension of scalars is the degreewise functor read on derived
categories. -/
def derivedExtensionScalarsIsoMapDerivedCategory (f : A →+* B)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, uB, max u uB v} f)] :
    (derivedExtensionScalarsGeneral.{u, v, uB} f).functor ≅
      (ModuleCat.extendScalars.{u, uB, max u uB v} f).mapDerivedCategory := by
  let F := ModuleCat.extendScalars.{u, uB, max u uB v} f
  let D := derivedExtensionScalarsGeneral.{u, v, uB} f
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u uB v} A) (ComplexShape.up ℤ))
    F.mapDerivedCategory F.mapDerivedCategoryFactors
  exact Functor.leftDerivedNatIso D.functor F.mapDerivedCategory D.comparison
    F.mapDerivedCategoryFactors.hom
    (HomologicalComplex.quasiIso (ModuleCat.{max u uB v} A) (ComplexShape.up ℤ)) (Iso.refl _)

end Exact

end BaseChange

end DCAG.LocalCohomology

end
