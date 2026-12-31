/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/QuasicoherentWeakSerre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Mathlib.CategoryTheory.Localization.LocallySmall
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Quotient.LocallySmall
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import SchemeTheory.Schemes.QcohShortExact.QcohExtension

/-!
# Quasi-coherent modules form a weak Serre subcategory

The quasi-coherent modules on a scheme `X` contain zero and are closed under kernels, cokernels and
extensions.  Hence the complexes with quasi-coherent cohomology form a triangulated subcategory of
`D(𝒪_X)`.

## Main results

* `isQuasicoherent_isWeakSerreClass`, `isQuasicoherent_isWeakSerre`: the weak Serre subcategory.
* `derivedQuasicoherent_isTriangulated`: the triangulated subcategory.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01LA, 06UP, 08D1
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

namespace DCAG.AlgebraicGeometry.QuasicoherentWeakSerre

open DCAG.AlgebraicGeometry.QuasicoherentColimits

/-! ### The weak Serre subcategory -/

variable (X : Scheme.{u})

/-- The zero module is quasi-coherent. -/
instance isQuasicoherent_containsZero :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ContainsZero :=
  letI 𝒪 : X.Modules := SheafOfModules.unit X.ringCatSheaf
  haveI : 𝒪.IsQuasicoherent := inferInstance
  ⟨kernel (𝟙 𝒪), (isZero_zero _).of_iso (kernel.ofMono (𝟙 𝒪)),
    (inferInstance : (kernel (𝟙 𝒪)).IsQuasicoherent)⟩

/-- Quasi-coherent `𝒪_X`-modules are closed under extensions. -/
instance isQuasicoherent_isClosedUnderExtensions :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := QcohExtension.isQuasicoherent_X₂_of_shortExact _ hS h₁ h₃

/-- The quasi-coherent modules contain zero and are closed under kernels, cokernels and extensions.
-/
instance isQuasicoherent_isWeakSerreClass :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsWeakSerreClass where

/-- If the four outer terms of an exact sequence of five modules are quasi-coherent, then so is the
middle one. -/
theorem isQuasicoherent_isWeakSerre :
    WeakSerre.IsWeakSerre (SheafOfModules.isQuasicoherent X.ringCatSheaf) := by
  refine ⟨inferInstance,
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).exists_prop_of_isWeakSerreClass,
    fun E h₀ h₁ h₃ h₄ ↦ ?_⟩
  exact prop_mid_of_exact₄
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_obj₂_of_exact)
    E.zero₀ E.zero₁ E.zero₂ E.exact₁ E.exact₂ E.exact₃ h₀ h₁ h₃ h₄

/-- The complexes with quasi-coherent cohomology form a triangulated subcategory of `D(𝒪_X)`. -/
instance derivedQuasicoherent_isTriangulated [HasDerivedCategory.{w} X.Modules] :
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _ (isQuasicoherent_isWeakSerre X)

end DCAG.AlgebraicGeometry.QuasicoherentWeakSerre
