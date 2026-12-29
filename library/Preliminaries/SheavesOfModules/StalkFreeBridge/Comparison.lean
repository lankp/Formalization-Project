/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkFreeBridge/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank

/-!
# From slice-site local generators to trivializations on an open subspace

Local freeness of a sheaf of modules on a scheme has two formulations.

* Mathlib's `SheafOfModules.LocalGeneratorsData` lives on the **slice site**: for a covering
  family `q.X : q.I → X.Opens` of the terminal object it carries, for each `i`, generating
  sections of `M.over (q.X i)`, a sheaf of modules over `X.ringCatSheaf.over (q.X i)` on the
  category `Over (q.X i)`. Local freeness, `LocalGeneratorsData.IsLocallyFreeData`, says each
  structure map `(q.generators i).π : free (q.generators i).I ⟶ M.over (q.X i)` is an
  isomorphism.
* `LocallyFreeRank.Trivialization`, from Stacks Tag 01C9, lives on the **open subspace**: it is
  an isomorphism `M|_U ≅ free ι` of sheaves of modules over `O_X|_U` on the category
  `Opens ↥U`, where the restrictions are the pushforwards along the open inclusion
  `Opens ↥U ⥤ Opens X`.

This file turns the first into the second, by composing the comparison functors
`AlgebraicGeometry.Scheme.Modules.overEquiv`, `AlgebraicGeometry.Scheme.Modules.overFunctorEquiv`
and `AlgebraicGeometry.Scheme.Modules.restrictFunctor` with
`SheafOfModules.GeneratingSections.map`, which transports generating sections along a
colimit-preserving functor matching the units. Tag 01C9's `restrictRing` is definitionally the
structure sheaf of the open subscheme, and its `inclF` is definitionally
`Scheme.Opens.ι.opensFunctor`.

## Main definitions

* `DCAG.StalkFreeBridge.restrictModIso`: Tag 01C9's restriction `restrictMod` of a sheaf of
  modules to an open set agrees with Mathlib's `Scheme.Modules.restrictFunctor` along the
  canonical open immersion.
* `DCAG.StalkFreeBridge.overEquivFunctor`: `Scheme.Modules.overEquiv`, written at the
  `SheafOfModules` spelling of its codomain.
* `DCAG.StalkFreeBridge.trivializationOfGeneratingSections`: generating sections of
  `M.over U` whose structure map is an isomorphism give a `LocallyFreeRank.Trivialization` of
  `M` on `U`, with the same index type.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf` carrying its
own `Category` instance, so an object or functor obtained at the `Scheme.Modules` spelling is one
unfolding away from the `SheafOfModules` spelling that `GeneratingSections.map` demands, and
instance search for `PreservesColimitsOfSize` does not cross that gap even with the instance in
the local context. `overEquivFunctor` states the comparison functor at the `SheafOfModules`
type, where the `PreservesColimitsOfSize` instance is found.

## References

* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe w u

namespace DCAG.StalkFreeBridge

variable {X : Scheme.{u}}

/-- Tag 01C9's restriction of a sheaf of modules to an open set is Mathlib's restriction along
the canonical open immersion of that open set. -/
def restrictModIso (U : X.Opens) (M : X.Modules) :
    LocallyFreeRank.restrictMod (X : TopCat.{u}) U X.ringCatSheaf M
      ≅ (Scheme.Modules.restrictFunctor U.ι).obj M :=
  (SheafOfModules.pushforwardCongr (by
    simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
    rfl)).app M

/-- `AlgebraicGeometry.Scheme.Modules.overEquiv`, written with its codomain spelled as a
category of sheaves of modules rather than as `Scheme.Modules`. -/
def overEquivFunctor (U : X.Opens) :
    SheafOfModules.{u} (X.ringCatSheaf.over U) ⥤ SheafOfModules.{u} U.toScheme.ringCatSheaf :=
  (Scheme.Modules.overEquiv U).functor

/-- The functor `overEquivFunctor U` preserves colimits. -/
instance preservesColimitsOfSize_overEquivFunctor (U : X.Opens) :
    PreservesColimitsOfSize.{u, u} (overEquivFunctor U) :=
  Adjunction.leftAdjoint_preservesColimits (Scheme.Modules.overEquiv U).toAdjunction

/-- The comparison of units for `overEquivFunctor`: the equivalence takes the structure sheaf of
the slice site to the structure sheaf of the open subscheme. -/
def overEquivUnitIso (U : X.Opens) :
    SheafOfModules.unit.{u} U.toScheme.ringCatSheaf ≅
      (overEquivFunctor U).obj (SheafOfModules.unit.{u} (X.ringCatSheaf.over U)) :=
  (Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf).symm

/-- A family of generating sections of `M.over U` whose structure map is an isomorphism is a
trivialization of `M` on `U` in the sense of Stacks Tag 01C9, on the same index type. -/
def trivializationOfGeneratingSections (U : X.Opens) (M : X.Modules)
    (G : (M.over U).GeneratingSections) [IsIso G.π] :
    LocallyFreeRank.Trivialization (X : TopCat.{u}) X.ringCatSheaf M U where
  ι := G.I
  iso := restrictModIso U M ≪≫ ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
    (asIso (G.map (overEquivFunctor U) (overEquivUnitIso U)).π).symm

/-- The index type of `trivializationOfGeneratingSections U M G` is that of `G`. -/
@[simp]
lemma trivializationOfGeneratingSections_ι (U : X.Opens) (M : X.Modules)
    (G : (M.over U).GeneratingSections) [IsIso G.π] :
    (trivializationOfGeneratingSections U M G).ι = G.I :=
  rfl

end DCAG.StalkFreeBridge

end
