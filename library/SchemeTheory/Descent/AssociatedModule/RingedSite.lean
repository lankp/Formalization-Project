/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/RingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf

/-!
# The small Zariski site of a scheme inside its big fppf site

An open `U` of a scheme `S` is a scheme over `S` by its open immersion, and an inclusion of
opens is a morphism of schemes over `S`. This makes the small Zariski site of `S` — the
category of opens of the underlying space of `S` — a subcategory of the big fppf category of
schemes over `S`, and the inclusion is a continuous functor of sites. It is therefore a
morphism of sites in the direction `(Sch/S)_fppf → S_Zar`, whose direct image is restriction
along the inclusion.

## References

* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
* [Stacks Project, Tag 03FE](https://stacks.math.columbia.edu/tag/03FE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.BigFppfOver

/-- An open subscheme of a scheme contained in a big fppf site is contained in it. -/
public theorem contains_opens (B : BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (U : S.Opens) : B.Contains (U : Scheme.{u}) :=
  Scheme.size_lt_of_isOpenImmersion U.ι hS

end AlgebraicGeometry.BigFppfOver

end
