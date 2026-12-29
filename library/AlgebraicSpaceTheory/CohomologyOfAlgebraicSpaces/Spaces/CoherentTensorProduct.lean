/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.UniverseLift
public import Preliminaries.ModulesOnSites.Sheaf.UliftTensorPresheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentTensorProduct

/-!
# Coherence of a tensor product of modules on an algebraic space

The tensor product `M ⊗_{𝒪_F} N` of two coherent `𝒪_F`-modules on an algebraic space `F` is
coherent. This is the tensor-product clause of Stacks 07UE, here without a local Noetherianity
hypothesis on `F`.

## Main definitions

* `PresheafOfModules.uliftSectionsSelfIso`: raising the universe of the sections of a presheaf
  of modules by a universe they already lie in gives an isomorphic presheaf.

## References

* [Stacks Project, Tag 07UE](https://stacks.math.columbia.edu/tag/07UE)
* [Stacks Project, Tag 03L6](https://stacks.math.columbia.edu/tag/03L6)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 07UA](https://stacks.math.columbia.edu/tag/07UA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace PresheafOfModules

/-- Raising the universe of the sections of a presheaf of modules `P` by a universe they already
lie in gives a presheaf isomorphic to `P`. -/
noncomputable def uliftSectionsSelfIso {C : Type*} [Category C]
    {R₀ : Cᵒᵖ ⥤ RingCat.{u}} (P : PresheafOfModules.{u} R₀) :
    P.uliftSections.{u} ≅ P :=
  isoMk (fun X ↦ (ULift.moduleEquiv (R := R₀.obj X) (M := P.obj X)).toModuleIso)
    (by intro X Y f; exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

end PresheafOfModules

end
