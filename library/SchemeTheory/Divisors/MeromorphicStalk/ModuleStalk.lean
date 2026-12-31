/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/MeromorphicStalk/ModuleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Stalks of a presheaf of modules: germs and induced maps

Let `O` be a presheaf of commutative rings on a topological space `X` and let `M` be a presheaf of
`O`-modules. The stalk of `M` is a module over the stalk of `O`. The germ maps are stated here for
sections of `M` as elements of the modules `M(U)`, and a morphism of presheaves of modules induces a
linear map of stalks.

## Main definitions

* `DCAG.ModuleStalk.presheafOn`: the underlying presheaf of abelian groups on `X` of a presheaf of
  `O`-modules
* `DCAG.ModuleStalk.germ`: the germ at `x` of a section of a presheaf of modules over an open
  neighbourhood of `x`, typed at the module carriers

## References

* [Stacks Project, Tag 007L](https://stacks.math.columbia.edu/tag/007L)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.ModuleStalk

variable {X : TopCat.{u}} {O : X.Presheaf CommRingCat.{u}}

/-- The underlying presheaf of abelian groups on `X` of a presheaf of `O`-modules. -/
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
