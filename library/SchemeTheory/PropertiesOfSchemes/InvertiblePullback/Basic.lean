/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertiblePullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic

/-!
# The pullback of an invertible module is invertible

This is proved for morphisms of ringed spaces ([Stacks, Tag 0B8L]), and stated for morphisms of
schemes for each form of the pullback functor.

## Main results

* `DCAG.InvertiblePullback.isInvertible_pullback`: the pullback of an invertible sheaf of modules
  along a morphism of ringed spaces is invertible.
* `DCAG.InvertiblePullback.isInvertibleModule_pullback`,
  `DCAG.InvertiblePullback.isInvertibleModule_schemeModulesPullback`: the same for schemes.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.RingedSpace

universe v u w

namespace DCAG.InvertiblePullback

/-! ### On a ringed space -/

section RingedSpace

attribute [local instance] modulePushforward_isRightAdjoint

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The pullback of an invertible sheaf of modules along a morphism of ringed spaces is invertible.
-/
@[stacks 0B8L]
theorem isInvertible_pullback (L : SheafOfModules.{u} (structureRingSheaf Y))
    [DCAG.SheafOfModules.IsInvertible Y.sheaf.obj (structureRingSheaf Y).property L] :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj (structureRingSheaf X).property
      ((pullbackFunctor f).obj L) := by
  obtain ⟨N, ⟨e⟩⟩ := (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := Y.sheaf.obj) (hO := (structureRingSheaf Y).property) L).mp inferInstance
  refine (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := X.sheaf.obj) (hO := (structureRingSheaf X).property)
      ((pullbackFunctor f).obj L)).mpr ⟨(pullbackFunctor f).obj N, ⟨?_⟩⟩
  exact ((DCAG.PullbackTensorIso.pullbackTensorIso f).app (L, N)).symm ≪≫
    (pullbackFunctor f).mapIso e ≪≫ RingedSpaceModuleAdjunction.modulePullbackObjUnitIso f

end RingedSpace

/-! ### On a scheme -/

/-- The pullback of an invertible module along a morphism of schemes is invertible, for the class
`DCAG.SheafOfModules.IsInvertible`. -/
instance isInvertible_pullback_ringCatSheaf {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [h : DCAG.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 M] :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((modulePullback f.toLRSHom.toShHom).obj M) :=
  @isInvertible_pullback _ _ f.toLRSHom.toShHom M h

/-- The pullback of an invertible module along a morphism of schemes is invertible, for the pullback
functor of ringed spaces. -/
instance isInvertibleModule_pullback {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [h : DCAG.Ample.IsInvertibleModule S M] :
    DCAG.Ample.IsInvertibleModule X ((modulePullback f.toLRSHom.toShHom).obj M) :=
  @isInvertible_pullback _ _ f.toLRSHom.toShHom M h

/-- The pullback of an invertible module along a morphism of schemes is invertible. -/
instance isInvertibleModule_schemeModulesPullback {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [DCAG.Ample.IsInvertibleModule S M] :
    DCAG.Ample.IsInvertibleModule X ((Scheme.Modules.pullback f).obj M) :=
  isInvertibleModule_pullback f M

/-- The restriction of an invertible module to an open subscheme is invertible. -/
instance isInvertibleModule_restrict {X : Scheme.{u}} (U : X.Opens) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] :
    DCAG.Ample.IsInvertibleModule U.toScheme
      ((modulePullback U.ι.toLRSHom.toShHom).obj L) :=
  isInvertibleModule_pullback U.ι L

end DCAG.InvertiblePullback
