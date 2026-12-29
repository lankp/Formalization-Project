/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/BivariantLemmas/DualBaseChangeCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.BivariantLemmas.VirtualNormalBundleBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import SchemeTheory.Divisors.Reflexive.DualMap

/-!
# The dual base-change map and composition of morphisms

Let `t : W ⟶ Y` and `g : Y ⟶ X` be morphisms of schemes and `N` a module on `X`.  The dual
base-change map `DCAG.Chow.pullbackDualMap` of [Stacks Project, Tag 0GMX] is defined for one
morphism at a time, and this file compares the map of the composite `t ≫ g` with the two maps of
the factors: the dual base-change map of `t ≫ g` agrees, modulo the pullback-composition
comparison `AlgebraicGeometry.Scheme.Modules.pullbackComp`, with the dual base-change map of `g`
pulled back along `t` followed by the dual base-change map of `t`.

## Implementation notes

Both statements are equalities of morphisms, and neither is proved by unfolding the construction
of `DCAG.Chow.pullbackDualMap`.  The pairing identity is proved by evaluating both sides on the
pure tensors of the canonical images of local sections of `N^∨` and of `N`, which determine a
morphism out of a tensor product of two inverse images
(`DCAG.PullbackUnitGenerators.tensor_hom_ext_of_unitSections`); on those sections both sides
are computed by `DCAG.Chow.pullbackEvaluation_unit_tmul` and
`AlgebraicGeometry.Scheme.Modules.pullbackComp_inv_unit`, and the composite of the two structure
morphisms appears as the structure morphism of the composite.  The map identity is then read off
the pairing identity by `DCAG.Chow.pullbackDualMap_eval`, which computes the dual base-change
map against evaluation, and extensionality for morphisms into a dual module.

The sections fed to the dual base-change map of the composite are arbitrary, not canonical
images, and that is the point: the two canonical images in the pairing identity sit on the *other*
side of `DCAG.Chow.pullbackDualMap_eval`, which is an identity for every local section.

The pullback is spelled `RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom` where
`DCAG.Chow.pullbackDualMap` is involved and `AlgebraicGeometry.Scheme.Modules.pullback g` where
the comparison of Mathlib is; the two are definitionally equal and the crossings happen inside
proofs given by `exact`, which tolerates them, rather than inside a `rw`, which does not.

## References

* [Stacks Project, Tag 0GMX](https://stacks.math.columbia.edu/tag/0GMX)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ReflexiveModules
open DCAG.SheafOfModules.TensorStalkRingedSpace (tensorSheafMap_app_toTensorSheafSection)
open DCAG.PullbackUnitGenerators
open scoped TensorProduct

universe u

namespace DCAG.Chow

noncomputable section

variable {W Y X : Scheme.{u}}

/-! ### Tools -/

/-- The inverse of an isomorphism of modules undoes it on local sections. -/
theorem iso_inv_val_app_hom_val_app {S : Scheme.{u}} {A B : S.Modules} (e : A ≅ B)
    (V : S.Opens) (x : A.val.obj (op V)) :
    e.inv.val.app (op V) (e.hom.val.app (op V) x) = x :=
  (comp_val_app e.hom e.inv V x).symm.trans
    (congrArg (fun f : A ⟶ A => f.val.app (op V) x) e.hom_inv_id)

end

end DCAG.Chow

end
