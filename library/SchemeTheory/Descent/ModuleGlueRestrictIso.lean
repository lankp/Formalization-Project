/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleGlueRestrictIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.ModuleGlueChartAdjunct
public import SchemeTheory.Descent.ZariskiModuleChartComparison

/-!
# Glueing data of modules from isomorphisms of restrictions

`DCAG.SheafOfModules.ModulesGlueData`, the shape in which Stacks 00AM is consumed in algebraic
geometry, gives its transitions as linear equivalences of sections over the opens contained in
two charts. This file constructs such glueing data from isomorphisms of sheaves of modules.

The input is a family of isomorphisms
`iso i j : (f i)_* (mod i)|_V ≅ (f j)_* (mod j)|_V`
of the restrictions to an open `V` of `S` contained in the ranges of the `i`-th and the `j`-th
chart, compatible with shrinking `V` and satisfying the cocycle condition on triple overlaps.
`AlgebraicGeometry.RestrictIsoGlueData.toModulesGlueData` turns such a family into glueing data,
whence a module on `S` restricting to `mod i` along each chart. This is the route
`AlgebraicGeometry.modulesGlueDataOfDescentData` takes for a descent datum along a covering by
open subschemes; here the charts are arbitrary open immersions `f i : Z i ⟶ S`, so the
construction applies to modules on schemes that are merely isomorphic to opens of `S`.

## Main results

* `AlgebraicGeometry.restrictLocal_comp` and `AlgebraicGeometry.restrictLocal_id`: restriction of
  a morphism of restrictions to a smaller open is functorial.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace Limits
open DCAG.SheafOfModules
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### Functoriality of the restriction of a morphism of restrictions -/

section RestrictLocal

variable {X : Scheme.{u}} {A B C : X.Modules} {V W : X.Opens}

/-- **Restriction to a smaller open is unital.** -/
theorem restrictLocal_id (hV : V ≤ W) :
    restrictLocal (𝟙 (Scheme.Modules.restrict A W.ι)) hV = 𝟙 _ := by
  simp [restrictLocal]

end RestrictLocal

end AlgebraicGeometry

end
