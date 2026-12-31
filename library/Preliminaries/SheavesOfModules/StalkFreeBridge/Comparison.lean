/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkFreeBridge/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank

/-!
# Trivializations of a sheaf of modules on an open subscheme

## Main definitions

* `DCAG.StalkFreeBridge.restrictModIso`: the restriction of `M` to `U` of `LocallyFreeRank` is the
  restriction along the open immersion of `U`.
* `DCAG.StalkFreeBridge.overEquivFunctor`: the equivalence of sheaves of modules on the site of open
  subsets of `U` with those on the scheme `U`, with values in `SheafOfModules`.
* `DCAG.StalkFreeBridge.overEquivUnitIso`: the functor `overEquivFunctor U` sends the structure
  sheaf to the structure sheaf.
* `DCAG.StalkFreeBridge.trivializationOfGeneratingSections`: a family of generators of `M` over `U`
  that is a basis is a trivialization of `M` on `U`.

## Main results

* `DCAG.StalkFreeBridge.preservesColimitsOfSize_overEquivFunctor`: the functor `overEquivFunctor U`
  preserves colimits.

## References

* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe w u

namespace DCAG.StalkFreeBridge

variable {X : Scheme.{u}}

/-- The restriction of `M` to `U` of `LocallyFreeRank` is the restriction along the open immersion
of `U`. -/
def restrictModIso (U : X.Opens) (M : X.Modules) :
    LocallyFreeRank.restrictMod (X : TopCat.{u}) U X.ringCatSheaf M
      ≅ (Scheme.Modules.restrictFunctor U.ι).obj M :=
  (SheafOfModules.pushforwardCongr (by
    simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
    rfl)).app M

/-- The equivalence of sheaves of modules on the site of open subsets of `U` with those on the
scheme `U`, with values in `SheafOfModules`. -/
def overEquivFunctor (U : X.Opens) :
    SheafOfModules.{u} (X.ringCatSheaf.over U) ⥤ SheafOfModules.{u} U.toScheme.ringCatSheaf :=
  (Scheme.Modules.overEquiv U).functor

/-- The functor `overEquivFunctor U` preserves colimits. -/
instance preservesColimitsOfSize_overEquivFunctor (U : X.Opens) :
    PreservesColimitsOfSize.{u, u} (overEquivFunctor U) :=
  Adjunction.leftAdjoint_preservesColimits (Scheme.Modules.overEquiv U).toAdjunction

/-- The functor `overEquivFunctor U` sends the structure sheaf to the structure sheaf. -/
def overEquivUnitIso (U : X.Opens) :
    SheafOfModules.unit.{u} U.toScheme.ringCatSheaf ≅
      (overEquivFunctor U).obj (SheafOfModules.unit.{u} (X.ringCatSheaf.over U)) :=
  (Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf).symm

/-- A family of generators of `M` over `U` that is a basis is a trivialization of `M` on `U`. -/
def trivializationOfGeneratingSections (U : X.Opens) (M : X.Modules)
    (G : (M.over U).GeneratingSections) [IsIso G.π] :
    LocallyFreeRank.Trivialization (X : TopCat.{u}) X.ringCatSheaf M U where
  ι := G.I
  iso := restrictModIso U M ≪≫ ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
    (asIso (G.map (overEquivFunctor U) (overEquivUnitIso U)).π).symm

/-- The trivialization has the index type of the family. -/
@[simp]
lemma trivializationOfGeneratingSections_ι (U : X.Opens) (M : X.Modules)
    (G : (M.over U).GeneratingSections) [IsIso G.π] :
    (trivializationOfGeneratingSections U M G).ι = G.I :=
  rfl

end DCAG.StalkFreeBridge

end
