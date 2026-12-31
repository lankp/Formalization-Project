/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/RingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Opens in the big fppf site

An open subscheme of a scheme of a big fppf site is a scheme of the site. Hence the opens of `S`
form a subcategory of the big fppf category over `S`.

## References

* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
* [Stacks Project, Tag 03FE](https://stacks.math.columbia.edu/tag/03FE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.BigFppfOver

/-- An open subscheme of a scheme contained in a big fppf site is contained in it. -/
theorem contains_opens (B : BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (U : S.Opens) : B.Contains (U : Scheme.{u}) :=
  Scheme.size_lt_of_isOpenImmersion U.ι hS

end AlgebraicGeometry.BigFppfOver

end
