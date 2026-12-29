/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatModuleCohomologyBaseChange/DerivedLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.OpenImmersionPullback

/-!
# Invertibility in the bounded below derived category is local on the scheme

A morphism of sheaves of modules on a scheme is invertible as soon as its restrictions to the
members of an open covering are, and this file carries that locality across to the bounded below
derived category: a morphism of `D⁺(𝒪_Y)` whose images under the derived inverse images along the
members of an open covering of `Y` are invertible is invertible.

The passage is cohomology. A morphism of `D⁺` is invertible exactly when it is invertible on every
cohomology sheaf (`CategoryTheory.DerivedCategory.Plus.isIso_iff`); restriction to an open
subscheme is exact, so its right derived functor commutes with cohomology
(`DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso`); and invertibility of a morphism of
sheaves of modules is local
(`DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_restrict`).

## References

* [Stacks Project, Tag 007T](https://stacks.math.columbia.edu/tag/007T)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

namespace DCAG.AlgebraicGeometry.ModuleBaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Locality of invertibility -/

/-- Invertibility of the image of a morphism of `D⁺` under the right derived functor of an exact
functor passes to cohomology: the derived functor of an exact functor commutes with cohomology, so
the exact functor applied to the cohomology of the morphism is invertible. -/
theorem isIso_map_homologyFunctor_map {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (E : C ⥤ D)
    [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {A B : DerivedCategory.Plus C} (φ : A ⟶ B)
    (h : IsIso (E.rightDerivedFunctorPlus.map φ)) (n : ℤ) :
    IsIso (E.map ((DerivedCategory.Plus.homologyFunctor C n).map φ)) := by
  exact (NatIso.isIso_map_iff (DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso E n) φ).1
    (Functor.map_isIso (DerivedCategory.Plus.homologyFunctor D n) _)

end DCAG.AlgebraicGeometry.ModuleBaseChange

end
