/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/AmpleAffineDiagonal.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.QuasicoherentComplexRepresentative
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Schemes with an ample invertible module have affine diagonal

A scheme with an ample invertible module is quasi-compact and separated ([Stacks, Tag 01PY]), so
its diagonal is affine. By [Stacks, Tag 08DB] every object of `D_QCoh(𝒪_X)` is then represented by
a complex of quasi-coherent modules.

## Main results

* `DCAG.AmpleNonvanishing.isSeparated_of_isAmple`: a scheme with an ample invertible module is
  separated.
* `DCAG.AmpleNonvanishing.isAffineHom_diagonal_of_isAmple`: a scheme with an ample invertible
  module has affine diagonal.
* `DCAG.AmpleNonvanishing.exists_quasicoherentComplex_iso_of_isAmple`: on a scheme with an ample
  invertible module every object of `D_QCoh(𝒪_X)` is the class of a complex of quasi-coherent
  modules.

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01PY](https://stacks.math.columbia.edu/tag/01PY)
* [Stacks Project, Tag 08DB](https://stacks.math.columbia.edu/tag/08DB)
* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample

universe u

namespace DCAG.AmpleNonvanishing

/-- A scheme with an ample invertible module is separated. -/
@[stacks 01PY]
theorem isSeparated_of_isAmple (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) : Scheme.IsSeparated X :=
  ((DCAG.AmpleBridge.isAmple_iff_isAmple X L).mp hL).isSeparated

/-- A scheme with an ample invertible module has affine diagonal. -/
theorem isAffineHom_diagonal_of_isAmple (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) :
    IsAffineHom (pullback.diagonal (terminal.from X)) :=
  let := isSeparated_of_isAmple X L hL
  inferInstance

/-- On a scheme with an ample invertible `𝒪_X`-module every object of `D_QCoh(𝒪_X)` is isomorphic in
`D(𝒪_X)` to the class of a cochain complex of quasi-coherent `𝒪_X`-modules. -/
@[stacks 08DB "on a scheme with an ample invertible module"]
theorem exists_quasicoherentComplex_iso_of_isAmple (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L)
    (K : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory) :
    ∃ G : CochainComplex
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ℤ,
      Nonempty (K.1 ≅ DerivedCategory.Q.obj
        (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj G)) :=
  let : CompactSpace X := hL.compactSpace
  let := isAffineHom_diagonal_of_isAmple X L hL
  exists_quasicoherentComplex_iso X K

end DCAG.AmpleNonvanishing
