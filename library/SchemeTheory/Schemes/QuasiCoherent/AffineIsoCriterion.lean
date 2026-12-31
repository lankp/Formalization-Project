/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineIsoCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import SchemeTheory.Schemes.PullbackSections.Affine
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.LimitsOfSchemes.AffineHom

/-!
# Isomorphisms of quasi-coherent modules on an affine scheme

## Main results

* `DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_app_top`: a morphism of quasi-coherent
  modules on an affine scheme is an isomorphism if it is one on global sections.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChange

/-- A morphism of quasi-coherent modules on an affine scheme which is an isomorphism on global
sections is an isomorphism. -/
theorem isIso_of_isIso_app_top {X : Scheme.{u}} [IsAffine X] {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (h : IsIso (φ.app ⊤)) : IsIso φ := by
  have hψ : IsIso (φ.app ((isAffineOpen_top X).fromSpec ''ᵁ
      (⊤ : (Spec Γ(X, ⊤)).Opens))) := by
    rw [ModuleLimits.image_top_fromSpec]; exact h
  have hbij : Function.Bijective (ConcreteCategory.hom
      (((Scheme.Modules.restrictFunctor (isAffineOpen_top X).fromSpec).map φ).app ⊤)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp hψ
  have hΓ : IsIso ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map
      ((Scheme.Modules.restrictFunctor (isAffineOpen_top X).fromSpec).map φ)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have hres : IsIso ((Scheme.Modules.restrictFunctor (isAffineOpen_top X).fromSpec).map φ) :=
    AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_moduleSpecΓ _ hΓ
  exact @isIso_of_reflects_iso _ _ _ _ _ _ φ
    (Scheme.Modules.restrictFunctor (isAffineOpen_top X).fromSpec) hres
    (reflectsIsomorphisms_of_full_and_faithful _)

end DCAG.AlgebraicGeometry.AffineBaseChange
