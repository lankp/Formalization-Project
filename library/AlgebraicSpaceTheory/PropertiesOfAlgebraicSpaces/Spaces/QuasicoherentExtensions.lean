/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CommonLemmas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart

/-!
# Extensions of quasi-coherent modules on an algebraic space

## Main results

* `AlgebraicGeometry.Space.isClosedUnderExtensions_quasicoherentSheaves`: an extension of
  quasi-coherent modules is quasi-coherent.
* `AlgebraicGeometry.Space.isWeakSerreClass_quasicoherentSheaves`: the quasi-coherent modules form a
  weak Serre subcategory of all modules.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 0754](https://stacks.math.columbia.edu/tag/0754)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An extension of quasi-coherent modules on an algebraic space is quasi-coherent. -/
theorem isClosedUnderExtensions_quasicoherentSheaves (X : AlgebraicSpaces B S hS) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O))).IsClosedUnderExtensions :=
  isClosedUnderExtensions_quasicoherentSheaves_schemeUniverse B S hS X.1 X.2

/-- The quasi-coherent modules on an algebraic space form a weak Serre subcategory of all
modules. -/
theorem isWeakSerreClass_quasicoherentSheaves (X : AlgebraicSpaces B S hS) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O))).IsWeakSerreClass :=
  have := isClosedUnderKernels_quasicoherentSheaves_schemeUniverse B S hS X.1 X.2
  have := isClosedUnderCokernels_quasicoherentSheaves B S hS X.1 X.2
  have := isClosedUnderExtensions_quasicoherentSheaves B S hS X
  quasicoherentSheaves_isWeakSerreClass B S hS X.1 X.2

end AlgebraicGeometry.Space
