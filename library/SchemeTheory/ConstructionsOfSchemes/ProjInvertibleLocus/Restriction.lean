/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjInvertibleLocus/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# The restricted site and the open subscheme agree on modules

Let `X` be a scheme and `U` an open of `X`. A sheaf of `𝒪_X`-modules restricts to `U` as a module on
the site `Over U`, by `SheafOfModules.over`, and as a module on the open subscheme, by
`AlgebraicGeometry.Scheme.Modules.pullback U.ι`. A module is trivial, and a morphism is invertible,
on one side if and only if it is on the other.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.restrictIsoUnitOfOverIsoUnit`: A module trivial on the
  restricted site of `U` restricts to a trivial module on the open subscheme `U`.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.pullbackIsoUnitOfOverIsoUnit`: A module that is
  trivial on the site `Over U` has trivial inverse image along `U.ι`: an isomorphism `U.ι^*M ≅ 𝒪_U`.

## Main results

* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_pullback_of_iso_unit`: A module trivial
  on the restricted site has invertible restriction to the open subscheme.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.isIso_restrictFunctor_map_of_isIso_over` and
  `DCAG.AlgebraicGeometry.ProjInvertibleLocus.isIso_pullback_map_of_isIso_over`: a morphism whose
  restriction to the restricted site is an isomorphism restricts to an isomorphism on the open
  subscheme.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.ProjInvertibleLocus

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable {X : Scheme.{u}} (U : X.Opens)

/-- The restriction of a module to the open subscheme `U` corresponds to its restriction to the site
`Over U` under `AlgebraicGeometry.Scheme.Modules.overEquiv`. -/
noncomputable def restrictIsoOverEquiv (M : X.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).obj M ≅
      (Scheme.Modules.overEquiv U).functor.obj (M.over U) :=
  ((Scheme.Modules.overFunctorEquiv U).app M).symm

/-- A module trivial on the restricted site of `U` restricts to a trivial module on the open
subscheme `U`. -/
noncomputable def restrictIsoUnitOfOverIsoUnit (M : X.Modules)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    (Scheme.Modules.restrictFunctor U.ι).obj M ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
  restrictIsoOverEquiv U M ≪≫ (Scheme.Modules.overEquiv U).functor.mapIso e ≪≫
    TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf

/-- A module that is trivial on the site `Over U` has trivial inverse image along `U.ι`: an
isomorphism `U.ι^*M ≅ 𝒪_U`. -/
noncomputable def pullbackIsoUnitOfOverIsoUnit (M : X.Modules)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    (Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫
    restrictIsoUnitOfOverIsoUnit U M e

/-- A module that is trivial on the site `Over U` has invertible pullback along the open immersion
`U.ι`. -/
theorem isInvertible_pullback_of_iso_unit (M : X.Modules)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback U.ι).obj M) :=
  DCAG.SheafOfModules.isInvertible_of_isTrivial ⟨pullbackIsoUnitOfOverIsoUnit U M e⟩

variable {M N : X.Modules}

/-- A morphism whose restriction to the restricted site of `U` is an isomorphism restricts to an
isomorphism on the open subscheme `U`. -/
theorem isIso_restrictFunctor_map_of_isIso_over (φ : M ⟶ N) (hφ : IsIso (φ.over U)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) := by
  rw [← NatIso.isIso_map_iff (Scheme.Modules.overFunctorEquiv U) φ]
  have := hφ
  exact inferInstanceAs (IsIso ((Scheme.Modules.overEquiv U).functor.map (φ.over U)))

end DCAG.AlgebraicGeometry.ProjInvertibleLocus
