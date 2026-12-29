/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/MeromorphicStalk/ModuleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk

/-!
# Stalks of a presheaf of modules: germs and induced maps

Let `O` be a presheaf of commutative rings on a topological space `X` and let `M` be a presheaf
of `O`-modules. Mathlib equips the stalk of the underlying presheaf of abelian groups with a
module structure over the stalk of `O`; this file provides the small amount of interface that
makes that structure usable: the germ map and the existence of representing sections *typed at
the module carriers* rather than at the abelian-group carriers, and the linear map induced on
stalks by a morphism of presheaves of modules, which Mathlib has only as a morphism of abelian
groups.

The retyping is load-bearing rather than cosmetic. Mathlib's stalk is `TopCat.Presheaf.stalk`
of `M.presheaf`, whose sections over an open set are `ToType (M.presheaf.obj (op U))`; the
module structure on them is found by instance search only at the spelling
`↑(M.obj (op U))`, so `r • m` does not even elaborate for a section produced by
`TopCat.Presheaf.exists_germ_eq`. The abbreviations below fix the spelling once.

## Main definitions

* `DCAG.ModuleStalk.presheafOn`: the underlying presheaf of abelian groups of a presheaf of
  modules, typed as a presheaf on the space so that the stalk and germ API applies.
* `DCAG.ModuleStalk.germ`, `DCAG.ModuleStalk.res`: the germ of a section of a presheaf of
  modules and its restriction, typed at the module carriers.

## Main results

* `DCAG.ModuleStalk.germ_smul`: the germ map is semilinear over the germ map of the presheaf
  of rings; `DCAG.ModuleStalk.res_smul`, `.res_res`, `.res_app` are the corresponding
  statements for restriction of sections.

## References

* [Stacks Project, Tag 007L](https://stacks.math.columbia.edu/tag/007L)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.ModuleStalk

variable {X : TopCat.{u}} {O : X.Presheaf CommRingCat.{u}}

/-- The underlying presheaf of abelian groups of a presheaf of `O`-modules, typed as a presheaf
on the space `X`, so that the `TopCat.Presheaf` stalk and germ API applies to it by dot
notation. -/
abbrev presheafOn (M : PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat)) :
    X.Presheaf AddCommGrpCat.{u} := M.presheaf

section Germs

variable (M : PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat))

/-- The germ at `x` of a section of a presheaf of modules over an open neighbourhood of `x`,
typed at the module carriers. -/
abbrev germ (U : Opens X) (x : X) (hx : x ∈ U) (m : ↑(M.obj (op U))) :
    ↑((presheafOn M).stalk x) := (presheafOn M).germ U x hx m

end Germs

end DCAG.ModuleStalk

end
