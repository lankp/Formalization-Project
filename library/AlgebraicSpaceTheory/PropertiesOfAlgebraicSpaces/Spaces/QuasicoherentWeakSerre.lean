/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentWeakSerre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentExtensions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.HomGlue

/-!
# Quasi-coherent modules on an algebraic space form a weak Serre subcategory

## Main results

* `AlgebraicGeometry.Space.instIsClosedUnderExtensionsQuasicoherentSheavesSchemeUniverse`:
  quasi-coherent modules on an algebraic space are closed under extensions.
* `AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`: the objects of `D(𝒪_F)`
  with quasi-coherent cohomology sheaves form a triangulated subcategory.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 06UQ](https://stacks.math.columbia.edu/tag/06UQ)
* [Stacks Project, Tag 0754](https://stacks.math.columbia.edu/tag/0754)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Quasi-coherent modules on an algebraic space are closed under extensions. -/
instance instIsClosedUnderExtensionsQuasicoherentSheavesSchemeUniverse :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderExtensions :=
  isClosedUnderExtensions_quasicoherentSheaves B S hS ⟨F, hF⟩

/-- Quasi-coherent modules on an algebraic space are closed under kernels. -/
instance isClosedUnderKernels_quasicoherentSheaves_schemeUniverse' :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderKernels :=
  isClosedUnderKernels_quasicoherentSheaves_schemeUniverse B S hS F hF

/-- Quasi-coherent modules on an algebraic space are closed under cokernels. -/
instance isClosedUnderCokernels_quasicoherentSheaves' :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderCokernels :=
  isClosedUnderCokernels_quasicoherentSheaves B S hS F hF

/-- The objects of `D(𝒪_F)` with quasi-coherent cohomology sheaves form a triangulated
subcategory. -/
instance isTriangulated_quasicoherentDerivedCategory :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)))).IsTriangulated := by
  set P := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
  exact DerivedCategoryB.derivedCategoryB_isTriangulated P
    ⟨inferInstance, P.exists_prop_of_isWeakSerreClass, fun E h₀ h₁ h₃ h₄ ↦
      ObjectProperty.prop_mid_of_exact₄ P.prop_obj₂_of_exact E.zero₀ E.zero₁ E.zero₂
        E.exact₁ E.exact₂ E.exact₃ h₀ h₁ h₃ h₄⟩

end AlgebraicGeometry.Space
