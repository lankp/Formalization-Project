/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedComparisonSupplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
import all AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivity
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SetTheory.Coverings
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SetTheory.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Preliminaries.Topology.Dimension.KrullSupplement

/-!
# The triangulated subcategory `D_QCoh(𝒪_F)` of an algebraic space

For an algebraic space `F`, the quasi-coherent `𝒪_F`-modules on its small étale site form a weak
Serre subcategory of all `𝒪_F`-modules, and the complexes with quasi-coherent cohomology form a
strictly full saturated triangulated subcategory `D_QCoh(𝒪_F)` of `D(𝒪_F)` (Stacks 06UQ).

## Main results

* `AlgebraicGeometry.Space.isWeakSerre_quasicoherentSheaves`: if quasi-coherent `𝒪_F`-modules
  are closed under kernels, cokernels and extensions, then in an exact sequence of five
  `𝒪_F`-modules whose four outer terms are quasi-coherent, the middle term is quasi-coherent.
* `AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory_of_qcohKernels`: under the
  same hypotheses, `D_QCoh(𝒪_F)` is a triangulated subcategory of `D(𝒪_F)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
    [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderKernels]
    [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderCokernels]

section WeakSerre

variable [(SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
    ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderExtensions]

/-- The five term formulation of `AlgebraicGeometry.Space.quasicoherentSheaves_isWeakSerreClass`:
in an exact sequence of five `𝒪_F`-modules whose four outer terms are quasi-coherent, the middle
term is quasi-coherent. -/
theorem isWeakSerre_quasicoherentSheaves :
    WeakSerre.IsWeakSerre
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))) := by
  refine ⟨inferInstance, ObjectProperty.exists_prop_of_isWeakSerreClass _,
    fun E h₀ h₁ h₃ h₄ => ?_⟩
  exact ObjectProperty.prop_mid_of_exact₄ (ObjectProperty.prop_obj₂_of_exact _)
    E.zero₀ E.zero₁ E.zero₂ E.exact₁ E.exact₂ E.exact₃ h₀ h₁ h₃ h₄

/-- **`D_QCoh(𝒪_F)` is a triangulated subcategory of `D(𝒪_F)`**, by Stacks 06UQ applied to the
weak Serre subcategory of quasi-coherent `𝒪_F`-modules. -/
instance isTriangulated_quasicoherentDerivedCategory_of_qcohKernels :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)))).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _
    (isWeakSerre_quasicoherentSheaves B S hS F hF)

/-- `D_QCoh(𝒪_F)` is strictly full: the complexes with quasi-coherent cohomology are closed under
isomorphism in `D(𝒪_F)`. -/
instance isClosedUnderIsomorphisms_quasicoherentDerivedCategory :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)))).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (isWeakSerre_quasicoherentSheaves B S hS F hF)

/-- `D_QCoh(𝒪_F)` is saturated: a retract in `D(𝒪_F)` of a complex with quasi-coherent cohomology
again has quasi-coherent cohomology. -/
instance isStableUnderRetracts_quasicoherentDerivedCategory :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)))).IsStableUnderRetracts :=
  DerivedCategoryB.derivedCategoryB_isStableUnderRetracts _
    (isWeakSerre_quasicoherentSheaves B S hS F hF)

end WeakSerre

end AlgebraicGeometry.Space

end
